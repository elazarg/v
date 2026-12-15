# Queue service round, first attempt

I used the version 1.0 task in `/tmp/v-next/experiment/task/task.md`, the project `README.md`, `docs/Language.md`, `docs/Funding.md` and relevant sections of `docs/Guide.md` and `docs/Resources.md`. These are predictions from the public rules before checking or executing anything.

## Two ticks

| Tick | Served in order | Budget after each queue | Updated pending | Unused |
| --- | --- | --- | --- | ---: |
| 1 | 3, 1, 2, 0 | 3, 2, 0, 0 | [3, 0, 3, 2] | 0 |
| 2 | 2, 0, 2, 2 | 7, 7, 5, 3 | [1, 0, 1, 0] | 3 |

At the start of each visit, the prefix has received exactly its priority service and the budget equals the input budget less that service. The suffix is untouched. Taking the minimum of the current count, remaining budget and limit gives the largest legal service. Saving it before either write keeps both subtractions consistent. Neither can underflow, even at the largest input word. There is no sum of queue lengths. Each call scans from the beginning with fresh arguments. Zero budget or limit makes every service amount zero, and an empty scan returns the input budget.

## Work and funding

I expect `steps infer` to give **15*n + 5** for the body. The initializer costs 2, scan setup 1 and return 2. Each visit pays 1 for traversal, 6 for three reads, two minima and a write, and 4 for each subtraction with two reads and a write. All visits execute even after exhaustion, so the body spends its entire grant.

I assume direct pool calls with immediate scalar literals, observing the returned words in the trace without binding them. Argument work is zero and dispatch adds one per call.

| Scope | Body reserved | Body spent | Dispatch | Liquid funding | Actual work | Refund |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Tick 1 | 65 | 65 | 1 | 66 | 66 | 0 |
| Tick 2 | 65 | 65 | 1 | 66 | 66 | 0 |
| Calls together | 130 | 130 | 2 | 132 | 132 | 0 |

With one opening draw, create an empty array for 1 step and push the four literals for 2, 3, 4 and 1 steps. Setup costs 11. Drop the array after the second call for 1. The full pool needs **144** host steps and a minimum opening draw of **144**, and spends **144**. With that draw the liquid balance goes from 133 after setup to 67, 1 and finally 0. Draw itself costs no work. No credits are held.

## Storage and assumptions

The array grows through capacities 1, 2 and 4. Peak occupancy during setup is 7 cells for the header and simultaneous old and new blocks of 2 and 4. After each call only the original 5 cells remain live, one header and four words. The one frame is released and reusable. Final cleanup leaves zero cells, frames and task slots live.

I expect a fixed length and capacity, zero scratch cells, zero task slots and a peak of one frame. The two word parameters, one local and single element traversal use constant space, and the body takes O(n + 1) work. No storage accumulates across calls.

The unspecified caller's result handling is the main uncertainty. If it uses `then word` to bind and then drops each result before the next operation, each tick adds two steps and briefly occupies a sixth cell. That would take 68 steps per tick with delivery and disposal, 136 for the pair and 148 for the full pool, with the same setup peak. I counted each built-in word minimum as one binary operation following the guide.
