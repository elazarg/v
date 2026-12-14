"""Supplementary checks on unchanged submissions, independent of scoring."""
from collections import defaultdict
import json
import shutil
import sys
import tempfile
from pathlib import Path

from hidden import oracle
from score import CAP, ROOT, execute, program, run


def audit(cli, source, cases):
    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / 'driver.v'
        shutil.copyfile(source, driver.with_name('stock.vlib'))
        stats = defaultdict(list)
        failed, probes = [], {}
        count = 0
        for case in cases:
            name = case['name']
            for size in range(1, len(case['moves']) + 1):
                count += 1
                prefix = oracle.evaluate(name, case['pairs'], case['moves'][:size])
                trial = execute(cli, driver, prefix, tight=True)
                if not trial['passed']:
                    failed.append(dict(name=name, length=size, observation=trial))
                    continue
                exit_name = prefix['expected']['exits'][-1]
                nth = len(case['pairs']) + size - 1
                call = trial['calls'][nth]
                stats[exit_name].append(call['spent'])
                assert call['op'] == 'stockMove'
                if exit_name in probes or not call['need']:
                    continue
                release = [0] * len(trial['calls'])
                release[nth] = trial['release'][nth] + CAP['stockMove'] - call['need'] + 1
                driver.write_text(program(prefix, tight=True, released=release)[0])
                _, error = run(cli, driver, 'check')
                probes[exit_name] = dict(name=name, length=size, need=call['need'],
                                         offered=call['need']-1, rejected=error)
        return dict(prefixes=count, failed=failed, deficits=probes, spent={
            tag: dict(count=len(steps), low=min(steps), high=max(steps))
            for tag, steps in stats.items()})


if __name__ == '__main__':
    cases = json.loads((ROOT / 'hidden/cases.json').read_text())
    print(json.dumps({tag: audit(Path(sys.argv[1]).resolve(), ROOT / 'attempt' / tag / 'stock.vlib', cases)
                      for tag in ('A', 'B')}, indent=2, sort_keys=True))
