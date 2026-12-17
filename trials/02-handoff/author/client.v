use "provider.vlib";

pool steps 128 cells 40 frames 2 delivers ([3,4], [90,12,12,15,15,19]) {
  array manifest;
  push manifest 3;
  push manifest 4;
  array tape;
  push tape 90;
  word serial = 12;
  word retry = 0;

  call loadPress(tape, serial) as (job);
  for stride in manifest upto 2 {
    resume(job, stride);
    match job {
      left {}
      right { set retry = stride + 1; }
    }
  }
  drop manifest;

  if retry {
    if fits resume job steps 22 cells 12 frames 2 {
      resume(job, retry);
      match job {
        left {}
        right {}
      }
    } else {}
  } else {}

  cancel(job) as (tape, serial);
  push tape serial;
  drop tape;
  drop serial;
  drop retry;
}
