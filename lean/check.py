"""Replay every project module against a compiled Mathlib v4.19.0 checkout."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


MODULES = (
    "Blocks", "Alphabet", "Content", "RankCount", "Rows",
    "Layers", "PartitionModel", "Stability", "Peak", "StrictlyFlattened",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", required=True, type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--work-dir", type=Path)
    args = parser.parse_args()
    project = Path(__file__).resolve().parent
    mathlib = args.mathlib.resolve()
    compiler = shutil.which(args.lean)
    if not compiler:
        raise SystemExit("Lean executable could not be located.")
    compiler = str(Path(compiler).resolve())
    version = subprocess.check_output([compiler, "--version"], text=True).strip()
    if "version 4.19.0," not in version:
        raise SystemExit(f"Expected Lean 4.19.0. Found {version}")
    pin = (project / "lean-toolchain").read_text().strip()
    if (mathlib / "lean-toolchain").read_text().strip() != pin:
        raise SystemExit("Incompatible Mathlib toolchain file.")
    libdir = Path(".lake/build/lib/lean")
    deps = [mathlib / libdir]
    deps.extend(p / libdir for p in sorted((mathlib / ".lake/packages").iterdir())
                if (p / libdir).is_dir())
    if not (deps[0] / "Mathlib/Data/Complex/Basic.olean").is_file():
        raise SystemExit("Compiled Mathlib dependencies are required.")
    print(version, flush=True)
    print(f"Toolchain: {pin}. Fresh project objects, trust level 0.", flush=True)
    with tempfile.TemporaryDirectory(dir=args.work_dir) as tmp:
        build = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, *deps])))
        for name in MODULES:
            source = project / f"{name}.lean"
            shutil.copyfile(source, build / source.name)
            cmd = [compiler, "-t", "0", "-DwarningAsError=true",
                   "-o", f"{name}.olean", source.name]
            result = subprocess.run(cmd, cwd=build, env=env, text=True,
                                    encoding="utf-8", errors="replace",
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(result.stdout, end="", flush=True)
            if result.returncode:
                raise SystemExit(result.returncode)
            for values in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result.stdout):
                axioms = {s.strip() for s in values.split(",") if s.strip()}
                if axioms - STANDARD_AXIOMS:
                    raise SystemExit(f"Unexpected axiom dependency: {axioms - STANDARD_AXIOMS}")
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            print(f"PASS {source.name}  SHA256 {digest}", flush=True)
    print(f"All {len(MODULES)} modules passed.", flush=True)


if __name__ == "__main__":
    run()
