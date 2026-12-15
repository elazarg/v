# Indicator device adapter

Run the existing [indicator](../../docs/Indicator.md) through a Unix socket pair on a Linux host. The Python standard library supplies a virtual sensor and lamp. The controller reads one end as stdin and writes to it as stdout. The adapter sends sensor samples and reads lamp commands on the other end.

From the repository root with a built executable, run the same sample sequence used by the [indicator replay](../../examples/io/indicator.replay).

```sh
python3 -B experimental/device/adapter.py --meter .lake/build/bin/v \
  31 30 44 101 45 29 0xff 32 0xfe 30
python3 -B experimental/device/test_adapter.py .lake/build/bin/v
```

The virtual lamp starts off. Stdout shows each command after the lamp applies its terminating LF.

```text
1
0
1
!
0
1
0
```

The `!` turns the lamp off and counts a sensor fault. The `0xfe` sample requests a reset, which emits an off command even when the lamp is already off. The final sample turns it back on. The adapter closes the sensor direction of the socket after sending that sample, leaving the lamp direction open for the controller's final off command. The stderr meter reports 10 input bytes, 14 output bytes, one rejected reading and 833 V steps.

The adapter polls both stream directions and stages one unsent sample at a time. It reads one byte at a time and retains at most one command byte between reads. The OS provides bounded socket queues and supplies readiness when they can make progress. The sample iterator and command callback must return promptly. The adapter turns the virtual lamp off and discards an unfinished command when the stream closes or the session fails. Malformed commands, truncated frames, a nonzero controller exit and an idle timeout surface as errors. Restarting a session clears the lamp output and any prior command prefix.

The tests compare complete commands with the existing [indicator oracle](../../tests/indicator.py), including a longer duplex exchange. They run the checked indicator with a replay that cuts the first on command short and a second replay that fails halfway through off while the virtual lamp is lit. The prefix in each run reaches the lamp across a real socket. Replay provides the reproducible transport schedule inside the controller. Tests also cover malformed bytes, output closing while the sensor keeps supplying samples, an unsuccessful child exit and idle timeout.

The controller admits the session with room for eight cells and bounds each dispatch by 88 steps and two frames. A board port still needs a sensor driver, a way to apply the lamp state and report faults, and a watchdog or equivalent shutdown path if the host or board stops running. Measure startup memory, peak stack and event latency on the target. The observations here cover the hosted byte stream and virtual lamp.
