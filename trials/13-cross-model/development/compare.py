"""Distinguish a lower inferred ceiling from an actual saving."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / 'tests'))
from selection_baseline import array_words, fields, trace_event
from shortlist import invoke, require


def compare(cli, tmp):
    provider = tmp / 'table.vlib'
    sample = tmp / 'example.v'
    sample.write_text((HERE / sample.name).read_text())
    source = (HERE / provider.name).read_text()
    load = '      set readAt = readAt + 2;'
    require(source.count(load + '\n      next;') == 2, 'expected two loading phases')
    fused = source.replace(load + '\n      next;', load)
    annotated = (HERE / 'amortized.vlib').read_text()
    proof = ' prove { amortize end by 2; }'
    require(annotated.count(proof) == 1, 'expected one cursor proof')
    guarded = annotated.replace(proof, '')
    for code, fits, reserved, spent in [
        (source, True, 1185, 529), (fused, False, 1505, 519),
        (guarded, False, 1505, 517), (annotated, True, 1244, 517),
    ]:
        provider.write_text(code)
        status = invoke(cli, 'check', provider, '--against', HERE.parent / 'control.vlib',
                        'opA', 'opB', accept=fits)
        if not fits:
            require('cannot prove 181*n + 57 ≤ 160*n + 128' in status, status)
        lines = invoke(cli, 'trace', sample).splitlines()
        a, _ = trace_event(lines, 'call opA(')
        b, _ = trace_event(lines, 'call opB(')
        require(fields(a)['reserved'] == reserved and fields(a)['spent'] == spent, a)
        require(fields(a)['result'] == 3 and
                array_words(a) == [4080, 16, 4096, 24, 4120, 2147483656, 0, 0], a)
        require(fields(b)['result'] == 2 and
                array_words(b) == [4080, 16, 4096, 2147483680, 0, 0, 0, 0], b)


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        compare(sys.argv[1], Path(tmp))
