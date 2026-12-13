"""Reference for Confirmed alarms in a telemetry log, task version 1."""

MARK = 1 << 31
MAX_WORD = (1 << 32) - 1


def output(data, args):
    """Close after the given sequence of tick arguments."""
    result = list(data)
    run_start = 0
    run_length = 0
    for index, (reading, command) in enumerate(zip(data, args)):
        if command >= MARK or reading < command:
            run_length = 0
            continue
        if run_length == 0:
            run_start = index
        run_length += 1
        if run_length == 2:
            result[run_start] |= MARK
        if run_length >= 2:
            result[index] |= MARK
    return result
