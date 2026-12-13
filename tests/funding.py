#!/usr/bin/env -S python3 -B
"""Exercise exact liquid gates, guaranteed refunds and fixed funding schedules."""

import argparse
from pathlib import Path
import re
import runpy
import shutil
import tempfile

from shortlist import LIBRARY, PROVIDERS, ROOT, invoke, require


def expect(cli, path, report):
    actual = invoke(cli, 'funding', path).strip()
    require(actual == report, f'{path}: expected {report}, got {actual}')


def reject(cli, path, message):
    for action in ('funding', 'check', 'trace'):
        error = invoke(cli, action, path, accept=False)
        require(message in error, error)


def local_cases(cli, path):
    def pool(body, steps=20):
        path.write_text('fn tick(n) steps exact 1 { inc; }\n'
                        f'pool steps {steps} cells 4 slots 1 frames 1 {{ {body} }}\n')

    pool('', 0)
    expect(cli, path, 'pool work<=0 minimum-initial=0')
    pool('draw 10; burn 7;')
    expect(cli, path, 'pool work<=0 minimum-initial=7 limiting-transfer=2 gate=7')
    pool('draw 2; array a;')
    reject(cli, path, "live handle 'a'")

    # Cancellation returns private fuel only after its own gate. A queue
    # drop also needs its full gate before releasing stored potential.
    for body, minimum, work, limit, gate in (
        ('spawn j tick(1, 0); grant j 10; cancel j; array a; drop a;', 13, 5, 4, 1),
        ('queue q; push q 8; drop q; array a; drop a;', 6, 6, 4, 2),
    ):
        pool(f'draw {minimum}; {body}')
        expect(cli, path, f'pool work<={work} minimum-initial={minimum} '
                          f'limiting-transfer={limit} gate={gate}')
        pool(f'draw {minimum-1}; {body}')
        reject(cli, path, f'need {gate} free steps, only {gate-1} guaranteed')

    # The second draw is too late to pay the release. Its host balance
    # already includes the release, so total draws can exceed pool steps.
    body = 'draw 9; burn 2; release 5; draw 8; burn 8;'
    pool(body)
    expect(cli, path, 'pool work<=0 minimum-first-draw=7 later-draws=8 releases=5 '
                      'minimum-host=12 limiting-transfer=3 gate=5')
    pool(body, 11)
    reject(cli, path, 'cannot draw 8 steps from host balance 7')
    pool(body.replace('draw 9;', 'draw 6;'))
    reject(cli, path, 'need 5 free steps, only 4 guaranteed')
    pool(body.replace('draw 9;', 'draw 7;'), 10)
    expect(cli, path, 'pool work<=0 minimum-first-draw=7 later-draws=8 releases=5 '
                      'minimum-host=10 limiting-transfer=3 gate=5')
    pool('draw 0; draw 8; burn 7;')
    expect(cli, path, 'pool work<=0 minimum-first-draw=0 later-draws=8 releases=0 minimum-host=8')

    # Two pending owners hold 68 steps. Settlement spends 77 but needs
    # only nine more liquid steps. Its successor uses the second draw.
    expect(cli, LIBRARY / 'settlement.v',
           'pool work<=91 minimum-first-draw=89 later-draws=2 releases=0 '
           'minimum-host=91 limiting-transfer=6 gate=9')


def providers(cli, path):
    # Repeat the public 64-item boundary probe with the original binder.
    render = runpy.run_path(str(ROOT / 'trials/04-latency/attempt/client.py'))['render']
    original = render(dict(latencies=[0, 1] * 32, target=64, minimum=0))
    expected = 'pool work<=325444 minimum-initial=325555 limiting-transfer=75 gate=2773'
    for name in (*PROVIDERS, 'descent.vlib'):
        shutil.copyfile(LIBRARY / name, path.parent / name)
    interface = path.with_name('shortlist.vlib')
    contract = (LIBRARY / 'shortlist.vlib').read_text()
    for provider in PROVIDERS:
        interface.write_text(contract.replace('heap.vlib', provider))
        path.write_text(original)
        expect(cli, path, expected)
        source = re.sub(r'^pool .*?\{', 'pool steps 325555 cells 231 slots 0 frames 3 {', original)
        source = re.sub(r'draw \d+;', 'draw 325555;', source)
        path.write_text(source)
        expect(cli, path, expected)
        trace = invoke(cli, 'trace', path).splitlines()
        require(trace[74].startswith('call latency_report('), trace[74])
        path.write_text(source.replace('325555', '325554'))
        reject(cli, path, 'need 2773 free steps, only 2772 guaranteed')

        # A refused loan funds the retry. The successful calls' different
        # settlement savings cannot finance an extra burn.
        client = (LIBRARY / 'shortlist.v').read_text()
        path.write_text(client)
        expect(cli, path, 'pool work<=3408 minimum-first-draw=1712 later-draws=1696 releases=0 '
                          'minimum-host=3408 limiting-transfer=12 gate=1692')
        path.write_text(client.replace('drop samples;', 'drop samples; burn 1;'))
        reject(cli, path, 'need 1 free steps, only 0 guaranteed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'client.v'
        local_cases(cli, path)
        providers(cli, path)
        error = invoke(cli, 'funding', path.with_name('shortlist.vlib'), accept=False)
        require('requires a pool client' in error, error)
    print('Pool funding checks passed.')


if __name__ == '__main__':
    main()
