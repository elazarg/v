// Try a full run. On refusal, write one marker if it fits.
// Both attempts own the original buffer on their refusal paths.
pool steps 78 cells 4 slots 0 frames 2 {
  use "tickets.vlib";

  own fn writeRun(array, word width, word value) returns array
  prove {
    when width == 0 grant <= 10, extra_cells <= 0;
    when width == 1 grant <= capacity + 13, extra_cells <= 2*capacity + width;
    grant <= capacity + width + 17, frames <= 2;
  } {
    call begin(width);
    match {
      Ready { call commit(value); }
      Refused {
        call begin(1);
        match {
          Refused {}
          Ready { call commit(0); }
        }
      }
    }
  }

  draw 78;
  array a;
  push a 9;
  array ballast;
  // The empty run fits. Both one-word requests are refused.
  let a = call writeRun(a, 0, 7);
  let a = call writeRun(a, 1, 7);
  let a = call writeRun(a, 4, 7);
  read a 0;
  drop ballast;
  let a = call writeRun(a, 4, 7);
  read a 1;
  drop a;

  array b;
  let b = call writeRun(b, 3, 7);
  read b 2;
  drop b;
}
