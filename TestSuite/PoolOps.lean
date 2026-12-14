import TestSuite.Support

namespace TestSuite.PoolOps
open V

private def testQueueOps : IO Unit := do
  let first := (Queue.empty.push 41).push 72
  requireCheck "empty queue has no pop" Queue.empty.pop.isNone
  requireCheck "enqueues store credits on the back stack"
    (first.items == [41, 72] && first.size == 2 && first.potential == 4)
  let some (head, tail) := first.pop | throw (IO.userError "missing first FIFO pop")
  let later := tail.push 99
  let some (next, last) := later.pop | throw (IO.userError "missing second FIFO pop")
  let some (final, emptyAgain) := last.pop | throw (IO.userError "missing third FIFO pop")
  requireCheck "pops preserve FIFO order through both stacks"
    ([head, next, final] == [41, 72, 99] && emptyAgain.size == 0)
  requireCheck "only empty-front pops pay the transfer cost"
    (first.popWork == 5 && tail.potential == 0 && later.popWork == 1 &&
      last.popWork == 3 && emptyAgain.potential == 0)

private def testPoolQueues : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 20 3 0 0 "
    draw 20;
    queue q;
    push q 41;
    push q 72;
    move q r;
    pop r;
    push r 99;
    pop r;
    pop r;
    drop r;
  ")
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "pool computes the exact queue budget and peak cell use"
    (summary.contains "work<=15" && summary.contains "free>=5" && summary.contains "cells=3")
  let log ← fromExcept (Pool.trace entries pool)
  let [first, second, third] := log.filter (·.contains "pop r ->")
    | throw (IO.userError "expected three pops from the moved queue")
  requireCheck "pool traces FIFO values in order through both stacks"
    (first.contains "pop r -> 41" && second.contains "pop r -> 72" && third.contains "pop r -> 99")
  requireCheck "queue trace accounts for the two reversals"
    (log.getLast?.any (·.contains "total host=0 free=5 work=15 burned=0"))
  let (entries, pool) ← preparePool (poolSource 10 2 0 0 "
    draw 10;
    queue q;
    push q 41;
    drop q;
    queue r;
    push r 72;
    drop r;
  ")
  let _ ← fromExcept (Pool.check entries pool)
  let queueProgram := poolSource 20 4 0 0
  for (label, body) in [
    ("moved-from queue handle", "queue q; move q r; push q 1; drop r;"),
    ("move cannot overwrite a queue", "queue q; queue r; move q r; drop r;"),
    ("move requires a distinct destination", "queue q; move q q; drop q;"),
    ("queue handle cannot be created twice", "queue q; queue q; drop q;"),
    ("queue handle cannot be dropped twice", "queue q; drop q; drop q;"),
    ("empty queue cannot be popped", "queue q; pop q; drop q;"),
    ("open queue handle at pool exit", "queue q;")
  ] do
    expectPoolError label (queueProgram ("draw 20; " ++ body))
  expectPoolError "a queue root uses one cell"
    (poolSource 5 0 0 0 "draw 5; queue q; drop q;")
  expectPoolError "queued entries use cells in addition to the root"
    (poolSource 5 1 0 0 "draw 5; queue q; push q 1; drop q;")
  expectPoolError "drop needs liquid before releasing stored queue credits"
    (poolSource 5 2 0 0 "draw 5; queue q; push q 1; drop q;")

private def testPoolCredits : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 5 0 0 0 "
    draw 4; release 3; draw 4; burn 5;
  ")
  let _ ← fromExcept (Pool.check entries pool)
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "host transfers consume no work and burns are recorded separately"
    (log.getLast?.any (·.contains "total host=0 free=0 work=0 burned=5"))
  for (label, body) in [
    ("draw cannot exceed host credits", "draw 6;"),
    ("burn cannot spend the host's undrawn credits", "burn 1;"),
    ("release cannot exceed liquid", "draw 3; release 4;"),
    ("burn cannot spend more liquid than drawn", "draw 3; burn 4;"),
    ("burn does not replenish the host", "draw 5; burn 5; draw 1;")
  ] do
    expectPoolError label (poolSource 5 0 0 0 body)

private def testBufferMuladd : IO Unit := do
  let maxWord := radix - 1
  let cases : List (List Nat × Nat × Nat) := [
    ([], 0, 0),
    ([], maxWord, maxWord),
    ([3], 10, 4),
    ([7, 11, 5], 12345, 67890),
    ([12, 0, 0], 0, 0),
    ([maxWord, maxWord], maxWord, maxWord),
    ([maxWord, maxWord, maxWord], maxWord, maxWord)
  ]
  let word := fun n =>
    match Word.ofNat? n with
    | some value => pure value
    | none => throw (IO.userError s!"test case is not a word: {n}")
  for (digits, factor, addend) in cases do
    let mut buffer := Buffer.empty
    for digit in digits do
      buffer := (buffer.push (← word digit)).after
    let original := digits.foldr (fun digit rest => digit + radix * rest) 0
    let result := buffer.muladd (← word factor) (← word addend)
    let expected := original * factor + addend
    let carry := expected / radix ^ digits.length
    let appended := if carry == 0 then 0 else 1
    let grew := appended == 1 && buffer.capacity == digits.length
    requireCheck s!"muladd on {digits} matches natural-number arithmetic"
      (result.after.toNat == expected && result.after.data.size == digits.length + appended)
    requireCheck s!"muladd on {digits} charges any appended word and resize separately"
      (result.work == 1 + digits.length + appended + (if grew then 1 + digits.length else 0) &&
        result.scratch == (if grew then buffer.capacity else 0))

private def testPoolArrays : IO Unit := do
  let resizing := "
    draw 30;
    queue q;
    push q 17;
    array a;
    push a 7;
    push a 8;
    push a 9;
    read a 0;
    write a 0 42;
    move a b;
    pop b;
    read b 0;
    pop b;
    pop b;
    drop b;
    drop q;
  "
  let (entries, pool) ← preparePool (poolSource 30 9 0 0 resizing)
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "array resize includes old and new buffers beside other live assets"
    (summary.contains "work<=22" && summary.contains "free>=8" && summary.contains "cells=9")
  let (_, small) ← preparePool (poolSource 30 8 0 0 resizing)
  expectErrorContaining "a final footprint that fits does not admit the resize peak"
    "need 9 cells, capacity 8 (7 after + 2 temporary)" (Pool.check entries small)
  let log ← fromExcept (Pool.trace entries pool)
  let [last, next, first] := log.filter (·.contains "pop b ->")
    | throw (IO.userError "expected three pops from the moved array")
  requireCheck "moving an array preserves indexed writes and LIFO order"
    (last.startsWith "pop b -> 9 " && next.startsWith "pop b -> 8 " &&
      first.startsWith "pop b -> 42 " && log.any (·.contains "read b 0 -> 42 "))
  requireCheck "array trace matches the static work with no task dispatches"
    (log.getLast?.any (·.contains "total host=0 free=8 work=22 burned=0"))
  let retained := "array a; push a 1; push a 2; pop a; pop a; "
  let (entries, pool) ← preparePool (poolSource 10 4 0 0
    ("draw 10; " ++ retained ++ "push a 9; drop a;"))
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "push reuses capacity after popping all words"
    (summary.contains "work<=10" && summary.contains "free>=0" && summary.contains "cells=4")
  expectPoolError "empty array still owns its allocated capacity"
    (poolSource 30 4 0 0 ("draw 30; " ++ retained ++ "queue q; push q 1; drop q; drop a;"))
  let (entries, pool) ← preparePool (poolSource 30 4 0 0
    ("draw 30; " ++ retained ++ "drop a; queue q; push q 1; drop q;"))
  let _ ← fromExcept (Pool.check entries pool)
  expectPoolError "an array header needs a cell"
    (poolSource 2 0 0 0 "draw 2; array a; drop a;")
  expectPoolError "a growing push must pay the copy and resize"
    (poolSource 5 4 0 0 "draw 5; array a; push a 1; push a 2; drop a;")
  for (label, body) in [
    ("uninitialized array index", "array a; read a 0; drop a;"),
    ("retained capacity is outside the read bounds",
      "array a; push a 0; pop a; read a 0; drop a;"),
    ("retained capacity is outside the write bounds",
      "array a; push a 0; pop a; write a 0 1; drop a;"),
    ("an empty array cannot be popped", "array a; pop a; drop a;"),
    ("moved-from array handle", "array a; move a b; push a 0; drop b;"),
    ("move cannot alias two array handles", "array a; array b; move a b; drop b;"),
    ("array handles cannot alias queues", "queue q; array q; drop q;"),
    ("index operations require an array", "queue q; push q 0; read q 0; drop q;"),
    ("muladd requires an array", "queue q; muladd q 1 0; drop q;"),
    ("an array must be dropped before exit", "array a;")
  ] do
    expectPoolError label (poolSource 30 8 0 0 ("draw 30; " ++ body))
  for (label, body) in [
    ("array push rejects a 33-bit word", "push a 4294967296;"),
    ("array write rejects a 33-bit word", "push a 0; write a 0 4294967296;"),
    ("muladd rejects a 33-bit factor", "muladd a 4294967296 0;"),
    ("muladd rejects a 33-bit addend", "muladd a 0 4294967296;")
  ] do
    expectPoolError label (poolSource 30 8 0 0 ("draw 30; array a; " ++ body ++ "drop a;"))
  let (entries, pool) ← preparePool (poolSource 6 2 0 0
    "draw 6; queue q; push q 4294967296; pop q; drop q;")
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "the array word limit does not apply to queues"
    (log.any (·.contains "pop q -> 4294967296"))

private def testPoolMuladd : IO Unit := do
  let carry := "array a; push a 4294967295; push a 4294967295; muladd a 4294967295 4294967295; "
  let (entries, pool) ← preparePool (poolSource 24 7 0 0 ("draw 24; " ++ carry ++
    "read a 0; read a 1; read a 2; muladd a 0 0; pop a; pop a; pop a; drop a;"))
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "muladd charges word work and a carry append, then reuses storage without a carry"
    (summary.contains "work<=24" && summary.contains "free>=0" && summary.contains "cells=7")
  let log ← fromExcept (Pool.trace entries pool)
  let [low, middle, high] := log.filter (·.contains "read a")
    | throw (IO.userError "expected three reads after maximum carry")
  requireCheck "maximum carry propagates through existing words and appends a new word"
    (low.contains "-> 0" && middle.contains "-> 0" && high.contains "-> 4294967295")
  let pops := log.filter (·.contains "pop a ->")
  requireCheck "muladd preserves length when its high words become zero"
    (pops.length == 3 && pops.all (·.startsWith "pop a -> 0 "))
  let (_, small) ← preparePool (poolSource 24 6 0 0 ("draw 24; " ++ carry ++ "drop a;"))
  expectErrorContaining "muladd carry growth needs both buffers live"
    "need 7 cells, capacity 6 (5 after + 2 temporary)" (Pool.check entries small)
  let (_, short) ← preparePool (poolSource 12 7 0 0 ("draw 12; " ++ carry ++ "drop a;"))
  expectErrorContaining "muladd carry append must pay its push and resize work"
    "need 7 free steps, only 6 guaranteed" (Pool.check entries short)

private def testPoolJobs : IO Unit := do
  let worker := "fn worker(n) steps at_most ifzero(7, 4) frames 1 {
    ifzero { inc; } else {}
  } "
  let budgetedJob := "draw 8; spawn j worker(3, 4); grant j 5; dispatch j;"
  let (entries, pool) ← preparePool (worker ++ poolSource 8 0 1 1 budgetedJob)
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "static job summary reserves the advertised fuel and frames"
    (summary.contains "work<=7" && summary.contains "free>=1" &&
      summary.contains "slots=1" && summary.contains "frames=1")
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "job dispatch uses the supplied initial register"
    (log.any (·.contains "dispatch j -> 4"))
  requireCheck "runtime job accounting returns all unspent private fuel"
    (log.getLast?.any (·.contains "total host=0 free=4 work=4 burned=0"))
  expectPoolError "static accounting cannot spend the runtime-only refund"
    (worker ++ poolSource 8 0 1 1 (budgetedJob ++ "burn 2;"))
  let (entries, pool) ← preparePool (worker ++ poolSource 20 0 1 1 "
    draw 20;
    spawn first worker(3, 4);
    grant first 5;
    cancel first;
    spawn second worker(3, 4);
    grant second 4;
    dispatch second;
    spawn third worker(3, 4);
    grant third 4;
    dispatch third;
    burn 3;
  ")
  let _ ← fromExcept (Pool.check entries pool)
  expectPoolError "dispatch needs the advertised frames"
    (worker ++ poolSource 8 0 1 0 budgetedJob)
  expectPoolError "spawning requires a job slot"
    (worker ++ poolSource 8 0 0 1 budgetedJob)
  expectPoolError "dispatch has an overhead tick in liquid credits"
    (worker ++ poolSource 7 0 1 1 "draw 7; spawn j worker(3, 4); grant j 5; dispatch j;")
  let jobProgram := fun body : String => worker ++ poolSource 20 0 2 1 ("draw 20; " ++ body)
  for (label, body) in [
    ("spawn requires a checked entry point", "spawn j missing(0, 0); cancel j;"),
    ("job grant must pay its overhead", "spawn j worker(0, 4); grant j 19; cancel j;"),
    ("dispatch cannot use the pool's liquid credits", "spawn j worker(0, 4); dispatch j;"),
    ("dispatch enforces the budget for the starting register",
      "spawn j worker(3, 0); grant j 5; dispatch j;"),
    ("dispatch cannot use another job's grant",
      "spawn j worker(0, 4); spawn k worker(0, 4); grant j 5; dispatch k; cancel j;"),
    ("job handle cannot be spawned twice", "spawn j worker(0, 4); spawn j worker(0, 4); cancel j;"),
    ("a cancelled job handle cannot be used", "spawn j worker(0, 4); cancel j; grant j 1;"),
    ("a moved job handle cannot still be dispatched",
      "spawn j worker(0, 4); grant j 4; move j k; dispatch j; cancel k;"),
    ("a dispatched job handle cannot be reused",
      "spawn j worker(0, 4); grant j 4; dispatch j; dispatch j;"),
    ("open job handle at pool exit", "spawn j worker(0, 4);")
  ] do
    expectPoolError label (jobProgram body)
  let loopWorker := "fn loop(n) steps exact 1 + 2*n { repeat n { inc; } } "
  let (entries, pool) ← preparePool (loopWorker ++ poolSource 11 0 1 0
    "draw 11; spawn j loop(3, 4); grant j 7; move j k; dispatch k;")
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "moving a job preserves its arguments and private credits"
    (log.any (·.contains "dispatch k -> 7") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=11 burned=0"))
  expectPoolError "dispatch evaluates the polynomial budget at its supplied n"
    (loopWorker ++ poolSource 10 0 1 0 "draw 10; spawn j loop(3, 4); grant j 6; dispatch j;")
  let (invalidDecls, emptyPool) ← fromExcept (parsePool
    ("fn bad(n) steps exact 2 { inc; } " ++ poolSource 0 0 0 0 ""))
  expectError "source contracts are checked even before an empty pool"
    ((check invalidDecls).bind fun entries => Pool.check entries emptyPool)

private def testPoolSpawnFromErrors : IO Unit := do
  let worker := "fn step(n) steps exact 1 { inc; } "
  for (label, detail, steps, body) in [
    ("spawn from empty queue", "queue 'q' is empty", 20, "draw 20; queue q; spawn j step(0, pop q);"),
    ("spawn from stale name", "no live handle 'q'", 20,
      "draw 20; queue q; push q 3; move q r; spawn j step(0, pop q);"),
    ("queue operand cannot be a job", "'q' is not a queue", 20,
      "draw 20; spawn q step(0, 3); spawn j step(0, pop q);"),
    ("spawn cannot reuse its queue's handle", "handle 'q' is already live", 20,
      "draw 20; queue q; push q 3; spawn q step(0, pop q);"),
    ("spawn cannot overwrite another handle", "handle 'j' is already live", 20,
      "draw 20; queue q; push q 3; queue j; spawn j step(0, pop q);"),
    ("spawn from queue needs liquid credit", "need 2 free steps, only 1 guaranteed", 5,
      "draw 5; queue q; push q 3; spawn j step(0, pop q);"),
    ("spawned job starts without private credit", "job 'j' needs 1 private steps, granted 0", 20,
      "draw 20; queue q; push q 3; spawn j step(0, pop q); dispatch j;")
  ] do
    let (entries, pool) ← preparePool (worker ++ poolSource steps 4 2 0 body)
    expectErrorContaining label detail (Pool.check entries pool)
  expectErrorContaining "spawn pop requires a queue name" "expected a source queue name"
    (parsePool (poolSource 20 4 2 0 "spawn j step(0, pop);"))

def run : IO Unit := do
  testQueueOps
  testPoolQueues
  testPoolCredits
  testBufferMuladd
  testPoolArrays
  testPoolMuladd
  testPoolJobs
  testPoolSpawnFromErrors

end TestSuite.PoolOps
