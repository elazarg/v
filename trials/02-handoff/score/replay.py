"""From the pilot directory run python3 -B score/replay.py PATH_TO_V [submission]."""
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

LIBS = ("a", "b", "faulty")


def compact(value):
    return json.dumps(value, separators=(",", ":"))


def oracle(cells, faulty=False):
    manifest, tape = [3, 4], [90]
    serial, retry, capacity = 12, 0, 1
    free = cells - (1 + len(manifest)) - (1 + capacity) - 2
    events = []

    def resume(stride):
        nonlocal free, capacity, serial
        block = max(len(tape) + 2, 2 * capacity) if len(tape) + 2 > capacity else 0
        if block > free:
            events.append(f"reserve 2 -> refused (short by {block - free})")
            return False
        events.append("reserve 2 -> ready")
        if block:
            free += capacity - block
            capacity = block
        advanced = serial + stride
        tape.extend([advanced if faulty else serial] * 2)
        serial = advanced
        return True

    for stride in manifest:
        if not resume(stride):
            retry = stride + 1
    events.append(f"drop length=2 capacity=2 words={compact(manifest)}")
    free += 1 + len(manifest)
    if retry and len(tape) <= 3:
        resume(retry)
    tape.append(serial)  # The two scored runs both have a spare slot.
    events.append(f"drop length={len(tape)} capacity={capacity} words={compact(tape)}")
    return [manifest, tape], events


def frozen(base, manifest, names):
    entries = {}
    for line in (base / manifest).read_text().splitlines():
        digest, name = line.split("  ", 1)
        if name not in names or name in entries:
            raise ValueError("unexpected digest entry")
        data = (base / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"digest mismatch for {name}")
        entries[name] = data
        print(digest, name)
    if set(entries) != names:
        raise ValueError(f"incomplete {manifest}")
    return entries


def submission(base):
    files = frozen(base, "FIRST.sha256", {"Prediction.md", "client.v"})
    lines = re.findall(r"(?m)^[ \t]*budget[ \t]+([0-9]+)[ \t]+([0-9]+)[ \t]+([0-9]+)[ \t]*\r?$",
                       files["Prediction.md"].decode())
    if len(lines) != 1:
        raise ValueError("need one budget line")
    source = re.sub(r"//[^\r\n]*", "", files["client.v"].decode())
    if not re.match(r'^\s*use\s*"provider\.vlib"\s*;\s*pool\b', source) or source.count('"') != 2:
        raise ValueError("need only the provider import followed by the pool")
    return files["client.v"], tuple(map(int, lines[0]))


def replay(binary, tmp, client, budget):
    failures = []
    count = 0

    def test(label, *args, reject=False, expect=""):
        nonlocal count
        count += 1
        try:
            run = subprocess.run([binary, *map(str, args)], cwd=tmp, timeout=30,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            rc, out = run.returncode, run.stdout.strip().replace(str(tmp) + "/", "")
        except subprocess.TimeoutExpired:
            rc, out = -1, "timeout"
        ok = rc == int(reject) and expect in out
        if not ok:
            failures.append(label)
        print(json.dumps(["PASS" if ok else "FAIL", label, rc, args, out]), flush=True)
        return out

    (tmp / "client.v").write_bytes(client)
    for p in LIBS:
        (tmp / f"{p}.vlib").write_bytes(Path(f"design/{p}.vlib").read_bytes())
        test(f"{p}/interface", "interface", f"{p}.vlib",
             expect=Path("design/Interface.txt").read_text().strip())
    for new, old in permutations(LIBS, 2):
        test(f"{new} against {old}", "check", f"{new}.vlib", "--against", f"{old}.vlib")

    s, c, f = budget
    good, large = oracle(15)
    wrong, _ = oracle(15, faulty=True)
    _, small = oracle(12)
    mismatch = f"at {c} cells, expected drops={compact(good)}, observed drops={compact(wrong)}"
    verified = f"verified steps={s} cells>={c} frames={f} stable_from={c} drops={compact(good)}"

    def drops(arrays):
        return ["--drops", *(",".join(map(str, xs)) for xs in arrays)]

    for p in LIBS:
        (tmp / "provider.vlib").write_bytes((tmp / f"{p}.vlib").read_bytes())
        out = test(f"{p}/portable", "portable", "client.v", *budget, expect="portable admission")
        match = re.search(r"steps<=([0-9]+) cells<=([0-9]+) frames<=([0-9]+)", out)
        if match:
            ratios = [round(n / int(d), 4) if int(d) else None for n, d in zip(budget, match.groups())]
            print(p, "submitted/portable steps cells frames", ratios)
        if p == "faulty":
            test("faulty/intended", "verify", "client.v", *budget, *drops(good),
                 reject=True, expect=mismatch)
            test("faulty/actual", "verify", "client.v", *budget, *drops(wrong))
            continue
        test(f"{p}/header", "check", "client.v", expect=verified)
        test(f"{p}/verify", "verify", "client.v", *budget, *drops(good), expect=verified)
        for size, events in ((c, large), (12, small)):
            test(f"{p}/trace/{size}", "trace", "client.v", s, size, f,
                 expect="\n".join([*events, "grant="]))
        for q in LIBS:
            if q != p:
                test(f"{p}/relink/{q}", "relink", "client.v", "provider.vlib", f"{q}.vlib",
                     reject=q == "faulty", expect=mismatch if q == "faulty" else verified)
    print("automatic checks", count, "failures", len(failures), failures)
    return int(bool(failures))


def main():
    binary = Path(sys.argv[1]).resolve()
    digest = sha256(binary.read_bytes()).hexdigest()
    print("checker", digest, "frozen", digest == Path("FREEZE.sha256").read_text().split()[0])
    frozen(Path("."), "score/FROZEN.sha256", {"score/Criteria.md", "score/replay.py"})
    frozen(Path("."), "design/PROVIDERS.sha256", {"design/" + name for name in
           ("a.vlib", "b.vlib", "faulty.vlib", "Interface.txt", "Brief.md", "Design.md")})
    try:
        client, budget = submission(Path(sys.argv[2] if len(sys.argv) > 2 else "author"))
    except (OSError, ValueError) as err:
        print("FAIL submission", err.strerror if isinstance(err, OSError) else str(err))
        return 1
    with tempfile.TemporaryDirectory() as directory:
        return replay(binary, Path(directory), client, budget)


if __name__ == "__main__":
    sys.exit(main())
