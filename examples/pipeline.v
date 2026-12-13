// Calibrate buffered readings. The extra two steps in the contract are held
// until a worker finishes, then returned with any other unspent private fuel.
fn calibrate(n) steps at_most 3 + 2*n {
  repeat n { inc; }
}

pool steps 44 cells 3 slots 1 frames 0 {
  draw 40;
  queue intake;
  push intake 0;
  move intake ready;
  pop ready; // Discard the synchronization marker.
  push ready 12;
  push ready 18;

  // Cancel the optional calibration trial and reuse its slot and fuel.
  spawn trial calibrate(1, 0);
  grant trial 5;
  cancel trial;

  // The first worker dequeues from the back stack, paying for its reversal.
  spawn first calibrate(2, pop ready);
  grant first 7;
  dispatch first;

  spawn second calibrate(1, pop ready);
  grant second 5;
  dispatch second;

  drop ready;
  release 3;
  burn 1;
}
