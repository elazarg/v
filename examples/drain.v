use "lib/drain.vlib";

pool steps 47 cells 10 frames 1 delivers ([30,20], [10]) {
  array data;
  push data 10;
  push data 20;
  push data 30;
  call start(data) as (job);
  array seen;

  // The first turn needs a larger public allowance than the next.
  resume(job);
  match job {
    left {
      unpack job as value job;
      push seen value;
      drop value;

      // Inspect the returned handle without opening or consuming it.
      if fits resume job steps 10 cells 5 frames 1 {
        resume(job);
        match job {
          left {
            unpack job as value job;
            push seen value;
            drop value;
            cancel(job);
          }
          right {}
        }
      } else {
        cancel(job);
      }
    }
    right {}
  }
  drop seen;
  drop job;
}
