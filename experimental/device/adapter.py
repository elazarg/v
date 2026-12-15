#!/usr/bin/env -S python3 -B
"""Run the hosted V indicator on a virtual sensor and lamp."""

import argparse
from pathlib import Path
from selectors import EVENT_READ, EVENT_WRITE, DefaultSelector
from socket import SHUT_WR, socketpair
from subprocess import Popen, TimeoutExpired
import sys


SERVICE = Path(__file__).resolve().parents[2] / 'examples' / 'io' / 'indicator.vlib'


class DeviceError(Exception):
    pass


class Lamp:
    """Apply a command only after receiving its line ending."""

    def __init__(self):
        self.lit = False
        self.sensor_faults = 0
        self.prefix = None

    def disconnect(self):
        self.prefix = None
        self.lit = False

    def receive(self, byte):
        prefix = self.prefix
        if not byte:
            self.disconnect()
            if prefix is not None:
                raise DeviceError('device stream closed during a lamp command')
        elif prefix is None and byte in (b'0', b'1', b'!'):
            self.prefix = byte
        elif prefix is not None and byte == b'\n':
            self.prefix = None
            self.lit = prefix == b'1'
            self.sensor_faults += prefix == b'!'
            return prefix + byte
        else:
            self.disconnect()
            raise DeviceError(f'invalid lamp command byte {byte.hex()}')
        return None


def controller_command(cli):
    return [cli, 'pipe', SERVICE, 'indicator', '--width', '2', '--steps', '88',
            '--frames', '2', '--cells', '8']


def exchange(device, samples, lamp, on_command, timeout):
    """Send a finite stream of samples from an iterator that yields promptly."""
    samples = iter(samples)
    sample = next(samples, None)
    with DefaultSelector() as selector:
        selector.register(device, EVENT_READ | EVENT_WRITE)
        while True:
            events = selector.select(timeout)
            if not events:
                raise DeviceError('timed out waiting for device stream progress')
            _, ready = events[0]
            if ready & EVENT_READ:
                try:
                    byte = device.recv(1)
                except BlockingIOError:
                    continue
                command = lamp.receive(byte)
                if command is not None:
                    on_command(command)
                if not byte:
                    if sample is not None:
                        raise DeviceError('device stream closed with samples pending')
                    return
            if ready & EVENT_WRITE:
                if sample is None:
                    device.shutdown(SHUT_WR)
                    selector.modify(device, EVENT_READ)
                else:
                    try:
                        sent = device.send(bytes([sample]))
                    except BlockingIOError:
                        continue
                    if not sent:
                        raise DeviceError('sensor stream closed during a sample')
                    sample = next(samples, None)


def run_device(command, samples, lamp, on_command, *, timeout=10, stderr=None):
    """Connect the child directly to the virtual device and clean up on exit."""
    lamp.disconnect()
    device, peer = socketpair()
    with device, peer:
        device.setblocking(False)
        with Popen(command, stdin=peer, stdout=peer, stderr=stderr) as controller:
            peer.close()
            try:
                exchange(device, samples, lamp, on_command, timeout)
                status = controller.wait(timeout=timeout)
                if status:
                    raise DeviceError(f'controller exited with status {status}')
            finally:
                lamp.disconnect()
                if controller.poll() is None:
                    controller.kill()


def parse_sample(token):
    value = int(token, 0)
    if not 0 <= value <= 255:
        raise argparse.ArgumentTypeError('reading must fit in one byte')
    return value


def print_command(command):
    sys.stdout.buffer.write(command)
    sys.stdout.buffer.flush()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('v', type=Path, help='path to the built v executable')
    parser.add_argument('samples', nargs='*', type=parse_sample, help='sensor bytes in decimal or hex')
    parser.add_argument('--meter', action='store_true', help='show the controller meter on stderr')
    args = parser.parse_args()
    command = controller_command(args.v.resolve())
    if args.meter:
        command.append('--meter')
    try:
        run_device(command, args.samples, Lamp(), print_command)
    except (DeviceError, OSError, TimeoutExpired) as error:
        parser.exit(1, f'{error}\n')


if __name__ == '__main__':
    main()
