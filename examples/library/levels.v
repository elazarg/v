// Set an angular encoder's first captured phase as the origin for this batch.
pool steps 93 cells 13 slots 0 frames 2 {
  use "levels.vlib";

  draw 93;
  array capture;
  push capture 4294967293;
  push capture 4294967295;
  push capture 2;
  push capture 0;
  push capture 77;
  call calibrate(capture, 8);
  read capture 2;
  drop capture;

  // A leading marker or an empty capture leaves the fallback origin in use.
  array missing;
  push missing 0;
  push missing 77;
  call calibrate(missing, 8);
  drop missing;

  array empty;
  call calibrate(empty, 8);
  drop empty;
}
