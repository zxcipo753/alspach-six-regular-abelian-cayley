"""Run the complete offline verification suite in fresh isolated Python interpreters.

Requires Python 3.8 or later (standard library only, zero floats, zero bare asserts).
Produces literally byte-identical output under:
    python3 -I -B verify_all.py
    python3 -O -I -B verify_all.py
"""
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    vdir = root / "verifiers"
    expected = {"verify_baseline.py", "verify_full_closure.py"}
    installed = {p.name for p in vdir.glob("verify_*.py")}
    if installed != expected:
        raise RuntimeError("Verifier manifest mismatch: " + str(installed ^ expected))

    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.append("-" + "O" * sys.flags.optimize)

    tex_path = root / "alspach_six_regular_abelian_cayley.tex"
    baseline_cmd = [sys.executable, *flags, str(vdir / "verify_baseline.py")]
    if tex_path.is_file():
        baseline_cmd.extend(["--tex", str(tex_path)])

    print("Running verifiers/verify_baseline.py", flush=True)
    subprocess.run(baseline_cmd, cwd=root, check=True)

    print("Running verifiers/verify_full_closure.py", flush=True)
    subprocess.run([sys.executable, *flags, str(vdir / "verify_full_closure.py")], cwd=root, check=True)

    print("PASS: all baseline and full-closure verifiers succeeded.", flush=True)


if __name__ == "__main__":
    main()
