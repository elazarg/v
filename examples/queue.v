use "lib/median-heaps.vlib";

// The root of this min-heap always has the earliest deadline.
proc enqueue(array jobs, word deadline) {
  push jobs deadline;
  call raiseLeaf(jobs, 0);
}

// Reserve the completion entry before changing the heap. If that fails,
// the next caller can dispatch exactly the same job.
proc dispatch(array jobs, array completed) {
  if read first = jobs[0] {
    reserve completed 1 {
      if pop last = jobs {
        call replaceRoot(jobs, last, 0);
        fill completed first;
      } else {
        cancel completed;
      }
    } else {}
  }
}

pool {
  array jobs;
  array completed;
  call enqueue(jobs, 8);
  call enqueue(jobs, 2);
  call enqueue(jobs, 7);
  call enqueue(jobs, 0);
  call enqueue(jobs, 2);
  call enqueue(jobs, 9);

  // Two extra polls exercise the empty case after a complete drain.
  repeat 8 { call dispatch(jobs, completed); }
  drop completed; // [0,2,2,7,8,9] with room for all six
  drop jobs;
}
