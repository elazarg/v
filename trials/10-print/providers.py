"""Pre-task conformance probes, independent of the client and task oracle."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROBES = [
    ([], [], 0, 1), ([0, 9], [0], 1, 1), ([8], [0, 5, 2], 1, 1),
    ([7], [9, 0, 0], 3, 3), ([7], [9, 0, 0], 3, 2),
    ([1], [1, 2, 0], 3, 3), ([3], [0], 2, 1), ([3], [0], 2, 2),
    ([], [0, 0, 4], 4294967295, 4), ([3, 0, 0], [0], 4, 2),
    ([0, 8, 0], [3, 1], 5, 5), ([4294967295, 1], [], 4, 1),
]


def cap(a):
    return 1 << (len(a) - 1).bit_length() if a else 0


def verify(cli, provider, path):
    shutil.copy(ROOT / provider / 'gate.vlib', path.parent)
    work = []
    for d, s, k, free in PROBES:
        n = len(d) + min(len(s), max(0, k - len(d)))
        accepted = n <= cap(d) or n <= free
        expected = d + s[:n-len(d)] if accepted else d
        value = (expected.index(0)+1 if 0 in expected else 0) if accepted else None
        # During setup push can need temporary space. Allocate the reader first.
        cells = 2 + cap(d) + cap(s) + free
        src = [f'pool steps 10000 cells {cells} slots 0 frames 3 {{',
               'use "gate.vlib"; draw 10000; array src;']
        src.extend(f'push src {w};' for w in s)
        src.append('array dst;')
        src.extend(f'push dst {w};' for w in d)
        src.extend([f'call stage(dst, src, {k}) then word answer {{ drop answer; }} else {{}};',
                    'drop dst; drop src; }'])
        path.write_text('\n'.join(src))
        out = subprocess.check_output([cli, 'trace', path], text=True).splitlines()
        event, = [x for x in out if x.startswith('call stage(')]
        fields = dict(re.findall(r'(\w+)=(\d+)', event))
        if (fields.get('result') != (str(value) if accepted else None)
                or ('-> ok ' if accepted else '-> full ') not in event
                or int(fields['reserved']) != 48*(len(d)+len(s))+32
                or (not accepted and int(fields['spent']) > 5)):
            raise ValueError(event)
        for name, words, capacity in [('dst', expected, max(cap(d), len(expected))), ('src', s, cap(s))]:
            line, = [x for x in out if x.startswith(f'drop {name} ')]
            if f'capacity={capacity} words={json.dumps(words)} ' not in line:
                raise ValueError(line)
        work.append(int(fields['spent']))
    return work


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps({p: verify(sys.argv[1], p, Path(tmp) / 'probe.v') for p in 'AB'}, indent=2))
