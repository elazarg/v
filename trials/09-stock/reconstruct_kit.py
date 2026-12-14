"""Recreate the sealed public kit from the original V revision."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
REVISION = '5b73e4adf60284a6ba72ea950b8dd704f3cdde84'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination', type=Path)
    parser.add_argument('--cli', type=Path, help='original executable, checked by SHA-256')
    args = parser.parse_args()
    kit = args.destination
    kit.mkdir(parents=True, exist_ok=False)
    for line in (ROOT / 'kit.sha256').read_text().splitlines():
        digest, name = line.split()
        if name == 'v':
            if args.cli is None:
                continue
            data = args.cli.read_bytes()
        else:
            source = name if name == 'README.md' else 'docs/' + name
            data = subprocess.check_output(['git', 'show', f'{REVISION}:{source}'])
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f'Changed kit file {name}')
        (kit / name).write_bytes(data)
        if name == 'v':
            (kit / name).chmod(0o755)
    shutil.copyfile(ROOT / 'public/task.md', kit / 'task.md')


if __name__ == '__main__':
    main()
