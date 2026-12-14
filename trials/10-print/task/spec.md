# Print queue admission

Implement `process` with array arguments `((backlog, incoming), permits)`. The two word arguments are `buffer_limit` and `payload_limit`, in that order. The named result row is `Decision`. Its tags, in order, are `NoSpace`, `Buffered`, `Heartbeat`, `Paused`, `NoPermit`, and `Accepted`. Every tag returns all three arrays in their original order.

The backlog and incoming arrays hold parts of a stream. A zero ends a job. A nonempty job begins with a nonzero queue ID followed by any number of nonzero payload words. A zero at the head of the backlog is a heartbeat. Each nonzero position in `permits` is one use for the queue ID at that position. A zero is a spent or empty permit slot. Duplicate permits are independent.

Each invocation makes exactly one call to `stage`, using `backlog` as the destination, `incoming` as the source, and `buffer_limit` as the limit. It makes this call before changing any array. If the call refuses, return `NoSpace` with all three arrays unchanged, even if a complete job was already waiting in the backlog.

When the call succeeds, remove from the front of `incoming` exactly as many words as the call appended to `backlog`. The position word `p` returned by `stage` determines what happens next.

- If `p` is zero, return `Buffered`.
- If `p` is one, remove the first backlog word and return `Heartbeat`.
- If `p` is greater than one and `p - 2` exceeds `payload_limit`, return `Paused` and leave the backlog as it is after staging.
- Otherwise, use the first backlog word as the queue ID and look for it in `permits`. Remove the first `p` backlog words, including the delimiter. If no permit matches, return `NoPermit`. If a permit matches, overwrite the first matching position with zero and return `Accepted`.

Process at most one job or heartbeat per invocation. Staged words stay transferred on every successful call, including `Buffered` and `Paused`. Prefix removals preserve the order of the surviving words. Array capacities stay as they were at entry except for any growth performed by `stage`. The invocation can allocate cells only for that growth.

For incoming capacities `c₁`, `c₂`, and `c₃`, let `capacity = 2 + c₁ + c₂ + c₃`. The resource limits per invocation are `300 * capacity + 512` steps, `4 * capacity + 4` extra peak cells, and six frames. The function must work with any amount of free space, including zero.

## Examples

Starting with `[[6], [8, 0, 0, 7, 0], [0, 6, 6, 7]]`, capacities `[4, 5, 4]`, and zero free cells gives the following results.

| Arguments | Tag | Backlog after call | Incoming after call | Permits after call |
| --- | --- | --- | --- | --- |
| `(3, 0)` | `Paused` | `[6, 8, 0]` | `[0, 7, 0]` | `[0, 6, 6, 7]` |
| `(4, 1)` | `Accepted` | `[0]` | `[7, 0]` | `[0, 0, 6, 7]` |
| `(3, 0)` | `Heartbeat` | `[7, 0]` | `[]` | `[0, 0, 6, 7]` |
| `(0, 0)` | `Accepted` | `[]` | `[]` | `[0, 0, 6, 0]` |

Starting with `[[4, 0], [9, 0], [4]]`, capacities `[2, 2, 1]`, and two free cells, the call `(3, 0)` returns `NoSpace`. The required replacement has three cells. The call `(2, 0)` then returns `Accepted`, leaving `[[], [9, 0], [0]]`. Another `(2, 0)` returns `NoPermit`, leaving `[[], [], [0]]`.
