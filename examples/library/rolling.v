pool steps 64 cells 7 slots 0 frames 1 {
  // Keep the most recent readings. An empty window stays empty.
  own fn slide(array, word reading) returns array
  prove {
    grant <= 2*capacity + 7, extra_cells <= 0, frames <= 1;
    progress with 0 free_cells;
  } {
    trim 1 from front;
    match {
      ok {
        reserve 1;
        match { ready { fill reading; } refused {} }
      }
      short {}
    }
  }

  draw 64;
  array readings;
  let readings = call slide(readings, 9);
  push readings 10;
  push readings 20;
  push readings 30;
  push readings 40;
  array left;
  array right;
  let readings = call slide(readings, 50);
  let readings = call slide(readings, 60);
  drop readings;
  drop left;
  drop right;
}
