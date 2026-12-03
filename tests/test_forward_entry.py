"""Offline checks for the public SpecBridge command boundary."""

import json
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock


ROOT = Path(__file__).resolve().parents[1]


class ForwardEntryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(
            ["cargo", "build", "--manifest-path", "specbridge-rs/Cargo.toml", "--locked", "-q"],
            cwd=ROOT,
            check=True,
        )
        cls.binary = ROOT / "target" / "debug" / "specbridge-rs"

    def check_config(self, **changes):
        config = {
            "schema": "specbridge-rs/v1", "repository": str(ROOT),
            "output": str(ROOT / "runs" / "offline-test"), "model": "gpt-6-luna",
            "task_ids": ["clever_0", "clever_1"], "scope": "subset",
            "profile": "improved", "stage": "forward", "prompt_profile": "predefined",
            "predefined": True, "forward_only": True,
            "task_concurrency": 2, "llm_concurrency": 32,
            "llm_admission_concurrency": 32, "lean_concurrency": 3,
            "wall_seconds": 28800,
        }
        config.update(changes)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "config.json"
            path.write_text(json.dumps(config), encoding="utf-8")
            return subprocess.run(
                [str(self.binary), "check-config", "--config", str(path)],
                cwd=ROOT, capture_output=True, text=True, check=False,
            )

    def test_forward_is_accepted(self):
        self.assertEqual(self.check_config().returncode, 0)

    def test_default_command_selects_packaged_prompts(self):
        import sys
        main = runpy.run_path(str(ROOT / "forward"), run_name="specbridge_test")["main"]
        captured = {}

        def capture(command, **kwargs):
            config_path = Path(command[-1])
            captured.update(json.loads(config_path.read_text(encoding="utf-8")))
            return subprocess.CompletedProcess(command, 1)

        with mock.patch.object(sys, "argv", ["forward"]), \
             mock.patch("subprocess.run", side_effect=capture):
            self.assertEqual(main(), 1)
        self.assertEqual(captured["prompt_profile"], "predefined")
        self.assertEqual(captured["stage"], "forward")
        self.assertEqual(captured["profile"], "improved")

    def test_training_and_evaluation_routes_are_rejected(self):
        training = self.check_config(stage="train", prompt_profile="weak", rounds=1)
        evaluation = self.check_config(forward_only=False)
        original = self.check_config(profile="paper")
        self.assertIn("predefined forward generation only", training.stderr)
        self.assertIn("predefined forward generation only", evaluation.stderr)
        self.assertIn("predefined forward generation only", original.stderr)

    def test_bundled_improved_source_is_required_and_hash_checked(self):
        with tempfile.TemporaryDirectory() as directory:
            repository = Path(directory)
            instances = repository / "clever-dataset" / "instances"
            originals = repository / "clever" / "src" / "lean4" / "human_eval"
            instances.mkdir(parents=True)
            originals.mkdir(parents=True)
            for number in (0, 1):
                shutil.copyfile(ROOT / "clever-dataset" / "instances" / f"clever_{number}.json",
                                instances / f"clever_{number}.json")
                shutil.copyfile(ROOT / "clever" / "src" / "lean4" / "human_eval" / f"problem_{number}.lean",
                                originals / f"problem_{number}.lean")
            self.assertEqual(self.check_config(repository=str(repository)).returncode, 0)
            path = instances / "clever_0.json"
            instance = json.loads(path.read_text(encoding="utf-8"))
            instance["source"]["lean_source"] += "\n-- altered source\n"
            path.write_text(json.dumps(instance), encoding="utf-8")
            result = self.check_config(repository=str(repository))
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("CLEVER dataset source hash mismatch", result.stderr)
            path.unlink()
            self.assertNotEqual(self.check_config(repository=str(repository)).returncode, 0)


if __name__ == "__main__":
    unittest.main()
