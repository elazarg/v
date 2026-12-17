use "lib/duet.vlib";
pool steps 99 cells 32 frames 2 delivers ([10], [], [20,30]) {
  array a;
  push a 10;
  push a 20;
  array b;
  push b 30;
  array seen;
  call startPair(a, b) as (job);
  resume(job);
  match job {
    left {
      unpack job as pair job;
      unpack pair as x y;
      push seen x;
      push seen y;
      drop x;
      drop y;
      resume(job);
      match job {
        left {
          unpack job as pair job;
          unpack pair as x y;
          push seen x;
          push seen y;
          drop x;
          drop y;
          cancel(job) as (a,b);
        }
        right { match job { left {} right {} } unpack job as a b; }
      }
    }
    right { match job { left {} right {} } unpack job as a b; }
  }
  drop a;
  drop b;
  drop seen;
}
