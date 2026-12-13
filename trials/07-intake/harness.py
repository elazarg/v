"""Reconstruct the frozen provider pair and run V without exposing the oracle to it."""

import hashlib
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(Path('tests').resolve()))
from variable_spare import DIRECT, LIBRARY
from selection_baseline import array_words, fields, trace_event


def verify(manifest):
    for line in (ROOT / manifest).read_text().splitlines():
        expected, name = line.split('  ', 1)
        if name == 'tool/direct.vlib':
            data = (DIRECT + '\n').encode()
        elif name in ('tool/tickets.vlib', 'tool/variable-retry.vlib'):
            data = (LIBRARY / Path(name).name).read_bytes()
        elif name == 'tool/v' or name.startswith('kit/') and name.endswith('.md'):
            # Historical CLI and documentation are needed only during the blind run.
            continue
        else:
            data = (ROOT / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f'{name} changed after sealing')


def install(folder, provider, client=None):
    for path in (client.glob('*.vlib') if client else ()):
        shutil.copyfile(path, folder / path.name)
    target = folder / 'space.vlib'
    if provider == 'tickets':
        shutil.copyfile(LIBRARY / 'variable-retry.vlib', target)
        shutil.copyfile(LIBRARY / 'tickets.vlib', folder / 'tickets.vlib')
    elif provider == 'direct':
        target.write_text(DIRECT + '\n')
    else:
        raise ValueError(provider)


def run(cli, folder, command, source):
    p = subprocess.run([cli, command, source], cwd=folder, capture_output=True,
                       text=True, timeout=25)
    if p.returncode or p.stderr:
        raise ValueError((p.stderr or p.stdout).strip())
    return p.stdout.splitlines()


def dropped(lines, name):
    event, state = trace_event(lines, f'drop {name} ')
    words = array_words(event)
    metadata = fields(event)
    if metadata['length'] != len(words):
        raise ValueError(event)
    return words, metadata['capacity'], fields(state)
