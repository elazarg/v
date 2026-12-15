"""Build isolated V clients for library differential tests."""

import argparse
from contextlib import contextmanager
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

from shortlist import LIBRARY, ROOT


def cli_path(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    return parser.parse_args().cli.resolve()


@contextmanager
def client_path(*modules):
    with TemporaryDirectory() as directory:
        for module in modules:
            name = module + '.vlib'
            copyfile(LIBRARY / name, Path(directory) / name)
        yield Path(directory) / 'case.v'


def array_source(name, words):
    return [f'array {name};', *(f'push {name} {word};' for word in words)]


def push_capacity(length):
    """Capacity after repeated pushes on an initially empty array."""
    return 1 << (length - 1).bit_length() if length else 0
