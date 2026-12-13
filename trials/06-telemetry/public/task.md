# Confirmed alarms in a telemetry log

Task version 1. Use the owning interface and submission rules in the harness.

The input array contains 0 to 32 readings in chronological order. Every reading is a word in 0 through 2,147,483,647 inclusive. The high bit of each slot is available as an alarm marker. The harness supplies 0 to 64 command words as separate calls to `tick`. All unsigned 32-bit command words are valid.

A telemetry collector confirms an alarm only after two consecutive high readings. Once an alarm is confirmed, the collector marks both confirming readings and each subsequent high reading in that run. A single high reading surrounded by normal readings is left unmarked. The threshold can change with each reading.

## Commands

- A command in 0 through 2,147,483,647 consumes the next unread reading if one exists. The reading is high if its original value is greater than or equal to the command. Otherwise the reading is normal and ends the current run of high readings.
- A command in 2,147,483,648 through 4,294,967,295 consumes the next unread reading if one exists and treats it as a gap. A gap remains unmarked and ends the current run.
- Once the array is exhausted, further commands have no effect. In particular, exhaustion never confirms a singleton.

## Returned array and cleanup

`openSession` starts with the first reading unread and no open run. `closeSession` is valid after any prefix, including immediately after open and after exhaustion. It returns an array of the original length and order. A consumed reading belonging to a run of at least two high readings in the consumed prefix has its high bit set, so its output value is its original value plus 2,147,483,648. All other readings are returned with their original values. Thus close discards the pending status of a singleton and leaves it unmarked. Close releases all private allocations and reservations and returns ownership of the data array. After the harness drops that array there must be no held credits, live cells or live frames.

The traversal must use constant work per open, tick, and close independent of the array length and command history. Each tick may examine at most the next unread input reading and may change at most that reading and its immediate predecessor. Open and close may not scan the log. The same library must handle every input and every command prefix.

## Limits

Grant counts new credits used for a call, including dispatch. An extra cell is any live cell beyond the initially loaded array cells, counted at peak during each call. Frame counts the top-level call and any nested calls at peak.

| Call | Maximum grant | Maximum extra cells | Maximum live frames |
| --- | ---: | ---: | ---: |
| `openSession` | 128 | 16 | 8 |
| `tick` | 256 | 16 | 8 |
| `closeSession` | 128 | 16 | 8 |

Between calls the session may retain at most 16 extra cells and 64 held credits. After close it must hold zero credits. Limits apply separately to each call, including calls on empty or exhausted input.

## Worked examples

The array `[9, 6, 2, 7, 8]` with commands `[9]` returns `[9, 6, 2, 7, 8]`. Adding command `6` returns `[2147483657, 2147483654, 2, 7, 8]`. Adding commands `3, 6, 4294967295` after that returns the same array. The reading `2` ends the first run, and the gap after reading `7` leaves that singleton unmarked.

The array `[4, 4, 4, 4]` with commands `[5, 4, 3, 2, 0]` returns `[4, 2147483652, 2147483652, 2147483652]`. The last command arrives after exhaustion.
