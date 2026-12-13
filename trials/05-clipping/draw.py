"""Pick a proposal using a precommitted baseline digest and the sealed list."""
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parent
proposals = (root / 'proposals.txt').read_bytes()
if len(proposals.decode().strip().splitlines()) != 4:
    raise SystemExit('expected four lines, one per proposal')
key = sha256((root / 'before.json').read_bytes()).digest()
seed = sha256(key + proposals).digest()
print('proposals', sha256(proposals).hexdigest())
print('draw', seed.hex())
print('selected', 1 + seed[0] % 4)
