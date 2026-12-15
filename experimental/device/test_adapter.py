#!/usr/bin/env -S python3 -B
"""Check the indicator and virtual lamp over a Unix socket pair."""

from itertools import repeat
from pathlib import Path
import sys
from tempfile import TemporaryDirectory, TemporaryFile
from types import SimpleNamespace
import unittest

from adapter import DeviceError, Lamp, controller_command, run_device

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests'))
from indicator import REPLAY, SAMPLE, oracle
from library_cases import cli_path
from pipe import meter_fields, save_replay


class DeviceTests(unittest.TestCase):
    cli = ROOT / '.lake/build/bin/v'

    def setUp(self):
        self.lamp = Lamp()
        self.applied = []
        self.command = [*controller_command(self.cli), '--meter']

    def record(self, command):
        self.applied.append((command, self.lamp.lit))

    def meter(self, stderr, **expected):
        stderr.seek(0)
        return meter_fields(SimpleNamespace(stderr=stderr.read()), **expected)

    def test_live_sample(self):
        self.lamp.receive(b'1')
        self.lamp.receive(b'\n')
        self.lamp.receive(b'0')

        def sensor():
            self.assertFalse(self.lamp.lit)
            self.assertIsNone(self.lamp.prefix)
            yield from SAMPLE

        expected, rejected = oracle(SAMPLE)
        with TemporaryFile() as stderr:
            run_device(self.command, sensor(), self.lamp, self.record, stderr=stderr)
            self.meter(stderr, read=10, written=14, rejected=rejected, waits=0,
                       attempts=18, grant=88, frames=2, cells=8, spent=833, held=0)
        self.assertEqual(b''.join(command for command, _ in self.applied), expected)
        self.assertEqual([state for _, state in self.applied],
                         [True, False, True, False, False, True, False])
        self.assertEqual(self.lamp.sensor_faults, 1)
        self.assertFalse(self.lamp.lit)

    def test_long_duplex_stream(self):
        samples = bytes(range(256)) + bytes([30, 45]) * 1024 + bytes([30, 254])
        expected, rejected = oracle(samples)
        with TemporaryFile() as stderr:
            run_device(self.command, samples, self.lamp, self.record, stderr=stderr)
            self.meter(stderr, read=len(samples), written=len(expected), rejected=rejected,
                       held=0)
        self.assertEqual(b''.join(command for command, _ in self.applied), expected)
        self.assertFalse(self.lamp.lit)

    def test_prefix_does_not_apply(self):
        self.assertIsNone(self.lamp.receive(b'1'))
        self.assertFalse(self.lamp.lit)
        self.assertEqual(self.lamp.receive(b'\n'), b'1\n')
        self.assertTrue(self.lamp.lit)
        self.assertIsNone(self.lamp.receive(b'!'))
        self.assertTrue(self.lamp.lit)
        self.assertEqual(self.lamp.sensor_faults, 0)
        self.assertEqual(self.lamp.receive(b'\n'), b'!\n')
        self.assertFalse(self.lamp.lit)
        self.assertEqual(self.lamp.sensor_faults, 1)

    def test_replay_stops_during_first_command(self):
        command = [*self.command, '--replay', REPLAY, '--attempts', '6']
        with TemporaryFile() as stderr:
            with self.assertRaisesRegex(DeviceError, 'closed during a lamp command'):
                run_device(command, (), self.lamp, self.record, stderr=stderr)
            self.meter(stderr, read=2, written=1, attempts=6, waits=3, held=0)
        self.assertEqual(self.applied, [])
        self.assertFalse(self.lamp.lit)
        self.assertIsNone(self.lamp.prefix)

    def test_transport_error_during_off_command(self):
        with TemporaryDirectory() as directory, TemporaryFile() as stderr:
            replay = save_replay(Path(directory) / 'failed.replay',
                                 ['read 1e', 'write 2', 'read 2d', 'write 1', 'error'])
            with self.assertRaisesRegex(DeviceError, 'closed during a lamp command'):
                run_device([*self.command, '--replay', replay], (), self.lamp,
                           self.record, stderr=stderr)
            self.meter(stderr, read=2, written=3, held=0)
            stderr.seek(0)
            self.assertIn(b'transport error', stderr.read())
        self.assertEqual(self.applied, [(b'1\n', True)])
        self.assertFalse(self.lamp.lit)
        self.assertIsNone(self.lamp.prefix)

    def test_malformed_command(self):
        child = [sys.executable, '-c', 'import os\nos.write(1, b"1\\n0X\\n1\\n")']
        with self.assertRaisesRegex(DeviceError, 'invalid lamp command byte 58'):
            run_device(child, (), self.lamp, self.record)
        self.assertEqual(self.applied, [(b'1\n', True)])
        self.assertFalse(self.lamp.lit)
        self.assertIsNone(self.lamp.prefix)

    def test_child_exit_after_complete_command(self):
        child = [sys.executable, '-c', 'import os\nos.write(1, b"1\\n")\nos._exit(7)']
        with self.assertRaisesRegex(DeviceError, 'controller exited with status 7'):
            run_device(child, (), self.lamp, self.record)
        self.assertEqual(self.applied, [(b'1\n', True)])
        self.assertFalse(self.lamp.lit)

    def test_closed_output_with_samples_pending(self):
        # The peer closes only its output. The adapter must notice EOF even
        # when the infinite sensor would otherwise fill the socket and stall.
        child = [sys.executable, '-c', 'import socket, signal\n'
                 's = socket.socket(fileno=1)\ns.shutdown(socket.SHUT_WR)\nsignal.pause()']
        with self.assertRaisesRegex(DeviceError, 'closed with samples pending'):
            run_device(child, repeat(30), self.lamp, self.record)
        self.assertEqual(self.applied, [])
        self.assertFalse(self.lamp.lit)

    def test_stalled_child(self):
        child = [sys.executable, '-c', 'import signal\nsignal.pause()']
        with self.assertRaisesRegex(DeviceError, 'timed out waiting for device stream progress'):
            run_device(child, (), self.lamp, self.record, timeout=0.2)
        self.assertEqual(self.applied, [])
        self.assertFalse(self.lamp.lit)


if __name__ == '__main__':
    DeviceTests.cli = cli_path(__doc__)
    unittest.main(argv=[sys.argv[0]])
