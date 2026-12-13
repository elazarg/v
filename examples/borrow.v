// Read one decimal digit into a limb accumulator, then advance the counter
// within its resulting word width.
pool steps 43 cells 7 slots 0 frames 1 {
  fn update(mut array buf, word factor, word carry) steps at_most 3*n + 7 {
    try reserve buf else return;
    for digit in buf {
      mac digit factor carry;
    }
    if carry == 0 { return; }
    push buf carry;
  }

  fn incrementFixed(mut array buf, word one, word carry) steps infer {
    for digit in buf {
      if carry == 0 { return; }
      mac digit one carry;
    }
    return;
  }

  draw 34;
  array a;
  push a 4294967295;
  push a 4294967295;

  // Prepare and inspect the next digit in a scratch word.
  array temp;
  push temp 6;
  call incrementFixed(temp, 1, 1);
  read temp 0;

  // The scratch array prevents a resize while both buffers are live.
  // Free it and use the returned escrow to retry before the next draw.
  call update(a, 10, 7) else {
    drop temp;
    call update(a, 10, 7);
  };

  draw 9;
  // The first word absorbs the increment, so the loop skips the last word.
  call incrementFixed(a, 1, 1);
  read a 0;
  read a 1;
  read a 2;
  drop a;
}
