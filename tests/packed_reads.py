"""Compare bounded paired reads with and without the cursor proof."""
import argparse
from pathlib import Path
import re
import tempfile

from selection_baseline import fields, trace_event, array_words
from shortlist import invoke, require


ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / 'examples/library/packed-reads.v'
PROOF = ' prove { amortize pos by 2; }'
WORD_MAX = (1 << 32) - 1


def check_case(cli, path, source, words, start):
    # Keep the example's function verbatim and replace only its pool commands.
    setup, _, _ = source.partition('  draw 1000;')
    commands = ['  draw 1000;', '  array readings;']
    commands.extend(f'  push readings {word};' for word in words)
    commands.extend([f'  call unpackReadings(readings, {start});', '  drop readings;', '}'])
    program = setup + '\n'.join(commands) + '\n'

    traces = []
    reservations = []
    expected = list(words)
    checksum = 0
    for pos in range(start, len(words) - 1, 2):
        expected[pos + 1] = (expected[pos] + expected[pos + 1]) & WORD_MAX
        checksum = (checksum + expected[pos + 1]) & WORD_MAX

    for variant in (program, program.replace(PROOF, '')):
        path.write_text(variant)
        observed = invoke(cli, 'trace', path)
        call, _ = trace_event(observed.splitlines(), 'call unpackReadings(')
        got = fields(call)
        require(got['result'] == checksum and array_words(call) == expected, call)
        require(got['spent'] + got['returned'] == got['reserved'], call)
        reservations.append(got['reserved'])
        traces.append(re.sub(r'\b(?:reserved|returned)=\d+ ', '', observed))

    if traces[0] != traces[1]:
        raise ValueError('the proof changed the execution trace outside call reservations')
    if len(words) >= 8 and reservations[0] * 4 > reservations[1] * 3:
        raise ValueError(f'expected at least 25% lower reservation, got {reservations}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    source = EXAMPLE.read_text()
    if source.count(PROOF) != 1:
        raise ValueError('expected exactly one cursor proof in packed-reads.v')
    cases = [
        ([], 0),
        ([12], 0),
        ([12, 1], 0),
        ([120, 3, 137, 8, 152], 0),
        ([99, WORD_MAX, 3, 137, 8, 152], 1),
        ([12, 1], 1),
        ([12, 1], 2),
        ([12, 1], WORD_MAX - 2),
        ([12, 1], WORD_MAX - 1),
        ([12, 1], WORD_MAX),
        ([120, 3, 137, 8, 152, 1, 181, 9], 0),
    ]
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / EXAMPLE.name
        for words, start in cases:
            try:
                check_case(cli, path, source, words, start)
            except (OSError, ValueError) as error:
                raise SystemExit(f'words={words}, start={start}: {error}') from error
    print('Packed reading checks passed.')


if __name__ == '__main__':
    main()
