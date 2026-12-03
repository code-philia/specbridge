import Lake
open Lake DSL

package «my_project» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.24.0"

@[default_target]
lean_lib «my_project» where
roots := #[`CleverPrelude]
