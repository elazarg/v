#!/usr/bin/env -S python3 -B
"""Exercise the same galloping search with two explicit visit limits."""

from bisect import bisect_left
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

from explore import indexed
from loan import fixture, reject
from selection_baseline import array_words, fields
from shortlist import LIBRARY, invoke, require


def searches(cli, path):
    source = (LIBRARY / 'gallop.vlib').read_text()
    before, after = source.rsplit('repeat bits(len(a))', 1)
    fixed = before + 'repeat 32' + after
    # Both search brackets fit in bits(len(a)) halvings. The length-based
    # grant is smaller than the full word grant on short buffers.
    for length in (*range(18), 31, 32, 33, 63, 64, 65, 129):
        data = [i // 3 + 1 for i in range(length)]
        keys = [0, *range(1, length // 3 + 4), 4294967295]
        body = ['array a;', *(f'push a {v};' for v in data),
                *(f'call gallop(a, {key});' for key in keys), 'drop a;']
        bits = max(1, length.bit_length())
        probes = []
        for version, grant in [(fixed, 23 * bits + 814), (source, 48 * bits + 14)]:
            declarations = version.replace('at_most 48*bits(n) + 14', 'infer')
            fixture(path, declarations, '\n'.join(body), steps=100000, cells=512, frames=1)
            out, accesses = indexed(cli, path)
            events = [line for line in out.decode().splitlines() if line.startswith('call gallop(')]
            require(len(events) == len(keys), events)
            for key, event in zip(keys, events):
                detail = fields(event.split(' | ')[0])
                require(detail['result'] == bisect_left(data, key), event)
                require(array_words(event) == data, event)
                require(detail['reserved'] == grant == detail['spent'] + detail['returned'], event)
            probes.append(accesses)
        require(probes[0] == probes[1], probes)

    # The full word version exceeds this promise. Tightening the visit
    # limit proves it for every length without a special search rule.
    fixture(path, fixed)
    reject(cli, path, 'cannot prove')
    fixture(path, source)
    invoke(cli, 'check', path)


def controls(cli, path):
    for body, message in [
        ('repeat len(other) { break; }', 'is not the borrowed array'),
        ('repeat n { break; }', 'a literal, len(array) or bits(len(array))'),
        ('repeat 0 { load a[x] into x; next; }', 'not an index checked'),
        ('repeat 1 { set x = 0; }', "or 'break'"),
        ('repeat 1 { next i; }', "expected ';'"),
        ('repeat 1 { if index i = x in a { next; } else { load a[i] into x; break; } }',
         'not an index checked'),
        ('repeat 1 { if index i = x in a { set x = i; next; } else { break; } }',
         "unknown word 'i'"),
        ('repeat 1 { if index i = x in a { load a[i+1] into x; next; } else { break; } }',
         'name bound by'),
        ('repeat 1 { if index i = x in a { next; } else { break; } } repeat 1 { load a[i] into x; next; }',
         'not an index checked'),
        ('repeat 1 { if index x = x in a { next; } else { break; } }', 'shadows'),
        ('repeat 2 { if index i = x in other { next; } else { break; } }', 'is not the borrowed array'),
        ('for item in a { repeat 1 { break; } }', 'nested array loops'),
        ('repeat 1 { push a x; break; }', 'an indexed operation'),
    ]:
        fixture(path, f'fn bad(mut array a, word x) steps infer {{ {body} }}')
        reject(cli, path, message)


if __name__ == '__main__':
    with TemporaryDirectory() as directory:
        for test in (searches, controls):
            test(Path(sys.argv[1]), Path(directory) / 'case.v')
    print('Galloping searches, bounded path costs and scope checks passed.')
