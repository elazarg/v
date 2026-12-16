use "lib/record.vlib";

// Only nonzero samples go into the log. Count missed writes explicitly.
pool steps 71 cells 13 frames 2 delivers ([4,0,8,15], [4,8,15], [4,0]) {
  array samples;
  push samples 4;
  push samples 0;
  push samples 8;
  push samples 15;
  array log;
  word misses = 0;
  for x in samples upto 4 {
    if x { call record(log, misses, x); }
  }
  drop samples;
  array report;
  if read first = log[0] { push report first; } else { push report 0; }
  push report misses;
  drop log;
  drop report;
  drop misses;
}
