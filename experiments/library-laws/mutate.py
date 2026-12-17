"""Replay behavior changes against the shipped V contracts and Lean proofs."""

from os.path import relpath
from pathlib import Path
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
V = ROOT / ".lake/build/bin/v"

# For handwritten equations require a kernel mismatch at the named theorem.
# For a generated equation require the changed behavior in the law's goal.
MUTATIONS = [
    ("lib/insert", "set item = carry;", "set item = displaced;",
     "InsertProof", "Insert.CodeProof.resolved_eq"),
    ("lib/stack", "fill s value;", "fill s 0;",
     "Stack", "Stack.push_certified", ("error: 'change' tactic failed", "pushLaw", "=> 0#32")),
    ("lib/merge", "prefer x <= y", "prefer x >= y",
     "Merge", "Merge.body"),
    ("examples/lib/duet", "push a x;", "push a 0;",
     "Duet", "Duet.stepLinked",
     ("error: Type mismatch", "(push left x.value).fst.data", "0#32).fst.data = read a")),
]


def replace_once(path, original, replacement):
    text = path.read_text(encoding="utf-8")
    if text.count(original) != 1:
        raise ValueError(f"{path.name} needs exactly one occurrence of {original!r}")
    return text.replace(original, replacement)


def check(folder, library, original, replacement, proof, claim, expected=None):
    source = ROOT / f"{library}.vlib"
    changed = folder / source.name
    changed.write_text(replace_once(source, original, replacement), encoding="utf-8")
    subprocess.run([V, "check", changed, "--against", source], cwd=ROOT,
                   check=True, stdout=subprocess.DEVNULL)

    module = ROOT / "Proofs" / f"{proof}.lean"
    target = folder / module.name
    target.write_text(replace_once(module, f'"{relpath(source, module.parent)}"', f'"{changed.name}"'),
                      encoding="utf-8")
    result = subprocess.run(["lake", "env", "lean", target], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    errors = [line for line in result.stdout.splitlines() if "error:" in line]
    if expected is None:
        expected = (f"error: (kernel) declaration type mismatch, 'V.Library.{claim}.",)
    if (result.returncode != 1 or len(errors) != 1
            or not all(part in result.stdout for part in expected)):
        raise RuntimeError(f"Expected only a mismatch at {claim}\n{result.stdout}")
    print(f"{source.name} passed V replacement and failed at {claim}", flush=True)


if __name__ == "__main__":
    subprocess.run(["lake", "build", "v", "Proofs"], cwd=ROOT, check=True)
    with TemporaryDirectory() as tmp:
        copyfile(ROOT / "examples/lib/drain.vlib", Path(tmp) / "drain.vlib")
        for mutation in MUTATIONS:
            check(Path(tmp), *mutation)
