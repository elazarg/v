// Screen two telemetry blocks now and deliver them when the background is known.
pool steps 115 cells 7 slots 0 frames 2 {
  use "signal-review.vlib";

  draw 115;
  array north;
  push north 5;
  push north 8;
  let northReview = call beginSignalReview(north, 10);

  array south;
  push south 3;
  push south 10;
  let southReview = call beginSignalReview(south, 10);

  // Both blocks have been screened by the time the background arrives.
  word background = 6;
  let north = call finishSignalReview(northReview, word background);
  let south = call finishSignalReview(southReview, word background);
  drop background;
  drop north;
  drop south;

  // Cancel a later block before a background reading arrives.
  array late;
  push late 42;
  let pending = call beginSignalReview(late, 10);
  let raw = call cancelSignalReview(pending);
  drop raw;
}
