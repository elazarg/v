pool steps 72 cells 9 slots 0 frames 2 {
  use "duplex.vlib";

  own fn recordStereo(StereoAttempt, word left, word right) returns (array, array) {
    match {
      Ready { call fillStereo(left, right); }
      Refused {}
    }
  }

  own fn discardStereo(StereoAttempt) returns (array, array) {
    match {
      Ready { call cancelStereo(); }
      Refused {}
    }
  }

  draw 72;
  array left;
  push left 9;
  array right;
  push right 2;

  // The right reservation runs out of space, so the library cancels the left one.
  array ballast;
  let block = call reserveStereo(left, right, 2);
  let (left, right) = call recordStereo(block, 5, 7);
  read left 0;
  read right 0;

  // Release the ballast and retry. The left channel can reuse its capacity.
  drop ballast;
  let block = call reserveStereo(left, right, 2);
  let (left, right) = call recordStereo(block, 5, 7);
  read left 2;
  read right 2;
  drop left;
  drop right;

  // After acquiring both preview reservations, the caller discards the preview.
  array previewLeft;
  array previewRight;
  let block = call reserveStereo(previewLeft, previewRight, 2);
  let (previewLeft, previewRight) = call discardStereo(block);
  drop previewLeft;
  drop previewRight;
}
