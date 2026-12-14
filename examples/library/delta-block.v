// Encode two pairs. The first sample in each pair starts a segment.
pool steps 209 cells 7 slots 0 frames 4 {
  use "segmented-delta.vlib";

  own fn encodePair(SegmentedDelta) returns SegmentedDelta
  prove {
    grant <= 93, extra_cells <= 0, frames <= 3;
    progress with 0 free_cells;
  } {
    call contract advanceSegmentedDelta(1);
    call contract advanceSegmentedDelta(0);
  }

  own fn encodeBlock(array) returns array
  prove {
    grant <= 197, extra_cells <= 2, frames <= 4;
    progress with 2 free_cells;
  } {
    call contract startSegmentedDelta();
    call contract encodePair();
    call contract encodePair();
    call contract finishSegmentedDelta();
  }

  draw 209;
  array samples;
  push samples 9;
  push samples 4;
  push samples 17;
  push samples 21;
  let samples = call encodeBlock(samples);
  drop samples;
}
