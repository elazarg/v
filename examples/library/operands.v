pool steps 27 cells 7 slots 0 frames 2 {
  use "operands.vlib";

  draw 24;
  array frame;
  push frame 11;
  push frame 19;
  let result = call completeFrame(frame, 4, 4294967295);
  draw 3;
  let frame = call releaseFrame(result);
  drop frame;
}
