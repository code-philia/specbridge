import Lean

open Lean

structure Request where
  id : Nat
  source : String
  fileName : String := "proof.lean"
  prefixSource : String := ""
  prefixKey : String := ""
  auditTarget : Option String := none
  deriving FromJson

structure Response where
  id : Nat
  ok : Bool
  output : String
  checkpointKey : String := ""
  trustReport : String := ""
  deriving ToJson

structure Checkpoint where
  key : String
  state : Elab.Command.State

private def readRequest : IO (Option Request) := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then
    return none
  match Json.parse line >>= fromJson? with
  | .ok request => return some request
  | .error error => throw <| IO.userError s!"invalid REPL request: {error}"

private def renderMessages (messages : MessageLog) : IO String := do
  let rendered ← messages.toList.mapM (·.toString)
  return "\n".intercalate rendered

-- Retain anonymous declarations for the kernel dependency audit. A command
-- macro sees parsed syntax (including macro-expanded examples), never text in
-- comments or strings. Definitions also support examples whose type is data.
@[builtin_macro Lean.Parser.Command.declaration]
def retainTrustExample : Macro := fun stx => do
  let decl := stx[1]
  unless decl.isOfKind ``Lean.Parser.Command.«example» do
    Macro.throwUnsupported
  let name ← MonadQuotation.addMacroScope `proofTrustExample
  let declId := mkNode ``Lean.Parser.Command.declId #[mkIdent name, mkNullNode #[]]
  let replacement := mkNode ``Lean.Parser.Command.definition #[
    mkAtom "def", declId, decl[1], decl[2], mkNullNode #[]]
  return stx.setArg 1 replacement

private def trustAllowed : Array String := #[
  "propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool", "Lean.trustCompiler"
]

private def auditTrust (before : Elab.Command.State) (after : Elab.Command.State)
    (auditTarget : Option String) : Except String String := do
  let old := Std.HashSet.ofList (before.env.constants.toList.map (fun p => p.1.toString))
  let mut reports : Array Json := #[]
  for (name, _) in after.env.constants.toList do
    -- Exact environment names only, and only declarations created by this
    -- request. A checkpoint/import declaration cannot impersonate the target.
    if !old.contains name.toString &&
        (auditTarget.isNone || auditTarget == some name.toString) then
      let (_, audit) := ((Lean.CollectAxioms.collect name).run after.env).run {}
      let names := audit.axioms.toList.map Lean.Name.toString
      reports := reports.push (Json.mkObj [
        ("declaration", Lean.toJson name.toString),
        ("axioms", Lean.toJson names)
      ])
      for ax in names do
        unless (trustAllowed.toList).contains ax do
          throw s!"proof trust rejected dependency: {ax} (declaration {name})"
  if reports.isEmpty then
    match auditTarget with
    | some target => throw s!"proof trust target missing or not newly declared: {target}"
    | none => throw "proof trust report missing declarations"
  return (Json.arr reports).compress

private def trustResponse (response : Response) (report : String) : Response :=
  { response with trustReport := report }

private def loadBaseEnvironment (source fileName : String) :
    IO (Elab.Command.State × Array Name) := do
  let inputCtx := Parser.mkInputContext source fileName
  let (header, _, messages) ← Parser.parseHeader inputCtx
  let opts := Options.empty
  let moduleHeader := Elab.HeaderSyntax.toModuleHeader header
  let (env, messages) ← Elab.processHeaderCore (header.raw.getPos?.getD 0)
    moduleHeader.imports moduleHeader.isModule opts messages inputCtx
    (mainModule := `AgenticProverRepl)
  if messages.hasErrors then
    throw <| IO.userError (← renderMessages messages)
  return (Elab.Command.mkState env messages opts, moduleHeader.imports.map (·.module))

private def loadCheckpoint (baseState : Elab.Command.State)
    (baseImports : Array Name) (request : Request) :
    IO (Except String Elab.Command.State) := do
  if request.prefixSource.isEmpty then
    if request.prefixKey.isEmpty then
      return .ok baseState
    return .error "prefix checkpoint is not available"
  let inputCtx := Parser.mkInputContext request.prefixSource request.fileName
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let imports := (Elab.HeaderSyntax.toModuleHeader header).imports.map (·.module)
  if imports != baseImports then
    return .error "prefix import header differs from the REPL session document"
  let state ← Elab.IO.processCommands inputCtx parserState
    { baseState with messages := messages }
  if state.commandState.messages.hasErrors then
    return .error (← renderMessages state.commandState.messages)
  return .ok { state.commandState with messages := {} }

private def checkSource (baseState : Elab.Command.State) (baseImports : Array Name)
    (checkpoint? : Option Checkpoint) (request : Request) :
    IO (Response × Option Checkpoint) := do
  let inputCtx := Parser.mkInputContext request.source request.fileName
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let imports := (Elab.HeaderSyntax.toModuleHeader header).imports.map (·.module)
  if imports != baseImports then
    let checkpointKey := match checkpoint? with
      | some checkpoint => checkpoint.key
      | none => ""
    return ({
      id := request.id
      ok := false
      output := "candidate import header differs from the REPL session document"
      checkpointKey
    }, checkpoint?)
  let (checkpointState, checkpoint?) ← match checkpoint? with
    | some checkpoint =>
      if !request.prefixKey.isEmpty && checkpoint.key == request.prefixKey then
        pure (checkpoint.state, some checkpoint)
      else
        match ← loadCheckpoint baseState baseImports request with
        | .ok state => pure (state, some { key := request.prefixKey, state })
        | .error output =>
          return ({ id := request.id, ok := false, output }, checkpoint?)
    | none =>
      match ← loadCheckpoint baseState baseImports request with
      | .ok state => pure (state, some { key := request.prefixKey, state })
      | .error output =>
        return ({ id := request.id, ok := false, output }, none)
  let state ← Elab.IO.processCommands inputCtx parserState
    { checkpointState with messages := messages }
  let messages := state.commandState.messages
  let checkpointKey := match checkpoint? with
    | some checkpoint => checkpoint.key
    | none => ""
  let response : Response := {
    id := request.id
    ok := !messages.hasErrors
    output := ← renderMessages messages
    checkpointKey
  }
  if messages.hasErrors then
    return (response, checkpoint?)
  match auditTrust checkpointState state.commandState request.auditTarget with
  | .ok report => return (trustResponse response report, checkpoint?)
  | .error error => return ({ response with ok := false, output := response.output ++ "\n[proof-trust] " ++ error }, checkpoint?)

unsafe def main (args : List String) : IO UInt32 := do
  let sourceFile ← match args with
    | file :: _ => pure file
    | [] =>
      IO.eprintln "Usage: lean --run lean_repl.lean <source-file>"
      return 1

  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot
  enableInitializersExecution
  let source ← IO.FS.readFile sourceFile
  let (baseState, baseImports) ← loadBaseEnvironment source sourceFile
  IO.println (toJson { id := 0, ok := true, output := "ready" : Response }).compress
  (← IO.getStdout).flush

  let mut checkpoint? : Option Checkpoint := none
  repeat do
    let some request ← readRequest | break
    let (response, nextCheckpoint?) ← try
      checkSource baseState baseImports checkpoint? request
    catch error =>
      pure ({ id := request.id, ok := false, output := toString error }, none)
    checkpoint? := nextCheckpoint?
    IO.println (toJson response).compress
    (← IO.getStdout).flush
  return 0
