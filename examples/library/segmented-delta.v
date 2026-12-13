// Each command encodes one sample. The reset on the third sample starts a new segment.
pool steps 230 cells 7 slots 0 frames 2 {
  use "segmented-delta.vlib";

  draw 230;
  array samples;
  push samples 4294967294;
  push samples 3;
  push samples 17;
  push samples 21;
  let encoder = call startSegmentedDelta(samples);
  let encoder = call advanceSegmentedDelta(encoder, 0);
  let encoder = call advanceSegmentedDelta(encoder, 0);
  let encoder = call advanceSegmentedDelta(encoder, 1);
  let encoder = call advanceSegmentedDelta(encoder, 0);
  let encoder = call advanceSegmentedDelta(encoder, 0);
  let samples = call finishSegmentedDelta(encoder);
  drop samples;
}
