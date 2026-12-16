use "lib/segmented-delta.vlib";

// Reset before sample 17. The fifth invocation is a no-op after completion.
pool steps 230 cells 7 frames 2 delivers ([4294967294,5,17,4]) {
  array data;
  push data 4294967294;
  push data 3;
  push data 17;
  push data 21;
  call start(data) as (job);
  resume(job, 0);
  resume(job, 0);
  resume(job, 1);
  resume(job, 0);
  resume(job, 0);
  call finish(job) as (data);
  drop data;
}
