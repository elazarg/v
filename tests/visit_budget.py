"""Try to reuse invalid cursor facts on a later or different path."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from loan import reject
from selection_baseline import fields, trace_event
from shortlist import invoke, require


PAIRS = (Path(__file__).resolve().parents[1] / 'examples/library/packed-reads.v').read_text()
GUARD = 'if pos > 4294967293 { break; }'
ADVANCE = 'set pos = pos + 2;'


def negative(cli, path):
    # At six words a stride of three would pay for only two of three advances.
    for original, mutation, expected in (
        ('by 2;', 'by 3;', 'single cursor increment by 3'),
        ('by 2;', 'by 0;', 'positive stride'),
        ('by 2;', 'by 4294967296;', 'positive stride'),
        ('amortize pos', 'amortize missing', "unknown word 'missing'"),
        (GUARD, '', 'wraparound'),
        (GUARD, 'if pos > 4294967294 { break; }', 'wraparound'),
        (GUARD, 'if delta > 4294967293 { break; }', 'wraparound'),
        (GUARD, 'if pos > 4294967293 {}', 'wraparound'),
        ('last = pos + 1', 'last = pos', 'successful index check'),
        ('last = pos + 1', 'last = delta + 1', 'successful index check'),
        (ADVANCE, ADVANCE + ' ' + ADVANCE, 'single cursor increment'),
        (ADVANCE, 'set pos = 0;', 'single cursor increment'),
        (ADVANCE, 'set pos = delta + 2;', 'single cursor increment'),
        (ADVANCE, 'load data[first] into pos; ' + ADVANCE, 'overwritten by a load'),
        (ADVANCE, ADVANCE + ' load data[first] into pos;', 'overwritten by a load'),
        (ADVANCE, '', 'no advancing path'),
        ('set secondWord = 0;', ADVANCE, 'wraparound'),
        ('set secondWord = 0;', 'repeat 1 { break; }', 'without nested repeats'),
        ('steps infer', 'steps at_most 20*n + 24', 'cannot prove'),
    ):
        require(PAIRS.count(original) == 1, original)
        path.write_text(PAIRS.replace(original, mutation))
        reject(cli, path, expected)


def readers(cli, path):
    # The cursor indexes the shared reader. The public n includes both arrays.
    source = """pool steps 1000 cells 16 slots 0 frames 1 {
  fn total(mut array report, array samples) returns word steps infer {
    state s { pos = 0; sum = 0; }
    let item = 0;
    repeat len(samples) prove { amortize s.pos by 3; } {
      if s.pos > 4294967292 { break; }
      if index third = s.pos + 2 in samples {
        load samples[third] into item;
        set s.sum = s.sum + item;
        set s.pos = s.pos + 3;
      } else { break; }
      next;
    }
    return s.sum;
  }
  draw 1000; array out; array a;
  push a 7; push a 3; push a 2; push a 9; push a 4; push a 5; push a 6;
  call total(out, a);
  drop a; drop out;
}
"""
    for clause, cost, grant in [('prove { amortize s.pos by 3; }', '7*n + 19', 68),
                                ('', '19*n + 10', 143)]:
        path.write_text(source.replace('prove { amortize s.pos by 3; }', clause))
        summary = invoke(cli, 'check', path)
        require(cost in summary, summary)
        call, _ = trace_event(invoke(cli, 'trace', path).splitlines(), 'call total(')
        got = fields(call)
        require((got['result'], got['spent'], got['reserved']) == (7, 57, grant), call)


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        example = Path(tmp) / 'budget.v'
        negative(sys.argv[1], example)
        readers(sys.argv[1], example)
    print('Visit budget checks passed.')
