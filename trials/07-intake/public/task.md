# Offline parcel intake

A depot scans batches of consecutively numbered parcels while disconnected. It
keeps a primary upload queue and an overflow queue. The intake operator first
stages a batch by reserving room for the anticipated number of individual
tickets. A later operator reports the actual count. The depot publishes
individual tickets when possible, files a compact deferred record when the
staged queue cannot grow, and clears the provisional record even if the pool
cannot hold a deferred record.

Use the supplied `prepareCapture` operation in `space.vlib` and implement
these two named owning functions. Both take the owned primary and overflow in
that order and return the owned primary and overflow in the same order.

| Function | Inputs in order | Outputs in order |
| --- | --- | --- |
| `stageBatch` | array primary, array overflow, word first, word target, word minimum | array primary, array overflow |
| `finishBatch` | array primary, array overflow, word actual | array primary, array overflow |

Parcel numbers run from 0 through 2,147,483,647 and then wrap to 0.
`first` is a parcel number. Batch counts satisfy
`0 <= minimum <= target <= 4096` and `0 <= actual <= 4096`. The later count
may exceed the target. Queue prefixes
may contain arbitrary words except the pending marker 4,294,967,295. The
deferred marker is 4,294,967,294. An intake cycle passes the stage outputs
directly to finish. After finish the queues can start another cycle.

## Stage a batch

Try to reserve `max(2, target)` additional words on the primary queue using
`prepareCapture`. On Full, try `max(2, minimum)` on the overflow queue.
On Full again, try `max(2, minimum)` on the primary queue if that width is
strictly smaller than the first width. Stop at the first Ready. Append
`[first, 4294967295]` to the successful queue, leaving its other reserved
space available for finish. When all attempts return Full, return the two
original queues. Each attempt must continue with both arrays returned by
the preceding call.

## Finish a batch

Find the staged pair by checking the last word of each nonempty queue.
If neither queue ends in the pending marker, return both queues unchanged.
There is at most one staged pair. Remove the two staged words from its queue
and retain the first parcel number. Removing the words retains the allocation.

If `actual` is zero, return both queues immediately. Otherwise use
`prepareCapture` to reserve `actual` words on the queue that held the staged
pair, with the pair already removed. On Ready, append exactly `actual`
consecutive parcel numbers starting with `first`, wrapping as specified.
On Full, use `prepareCapture` to reserve three words on the other queue.
On Ready, append the deferred record `[4294967294, first, actual]` there.
On another Full, return the two cleaned queues. All preexisting words stay in
their original queues, in order.

## Budgets

The client uses at most three provider calls in stage and two in finish.
Pass the queue being reserved as the provider's second input and use the
specified width. Every append takes place within the spare capacity of a
Ready result. Hold only the two input arrays, with no
auxiliary pool allocation, array copies, or independent client growth. After
each function returns, the pool cells in use are the two array headers and
the slots in their returned capacities. During a call the allocation peak is
governed by the provider policy, including the old live buffer while new
slots are requested. The client uses constant scalar scratch space, constant
work in stage, and linear work in the number of words it appends in finish,
apart from the provider's work. Implement the policy for all valid inputs in
the owning client.

## Examples

Both queues start empty and the pool has 12 cells. Staging first parcel 40
with target 10 and minimum 3 returns primary `[40, 4294967295]` with capacity
10 and empty overflow with capacity 0. Finishing with actual 9 returns
primary `[40,41,42,43,44,45,46,47,48]` and empty overflow, with capacities
10 and 0.

Both queues start empty and the pool has 7 cells. Staging parcel 21 with
target 8 and minimum 2 stages the pair on overflow with capacity 2. Finishing
with actual 4 cannot grow overflow because its old two slots remain live
during the request. It returns primary `[4294967294,21,4]` with capacity 3
and empty overflow with capacity 2. With a pool of 6 cells, the same finish
returns both queues empty with capacities 0 and 2.
