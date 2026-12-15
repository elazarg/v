// Accept line 1's prefix and defer an empty line's LF until resume.
// Cancel line 2 after preparing its prefix and leave the arrays visible.
pool steps 2000 cells 30 slots 0 frames 3 {
  use "numbered.vlib";

  own fn deliver(array, array, word event, word accepted) returns (array, array) {
    call contract numbered(event);
    match {
      Read {}
      Write {}
      Reject {}
      End {}
      More {
        if accepted == 1 {
          call contract resumeLine();
          match {
            Read {}
            Write {}
            Reject {}
            End {}
            More { call contract cancelLine(); }
          }
        } else {
          call contract cancelLine();
        }
      }
    }
  }

  draw 2000;
  array state;
  push state 0;
  push state 0;
  push state 0;
  push state 0;
  array output;
  push output 0;
  push output 0;
  push output 0;
  push output 0;
  push output 0;
  push output 0;
  push output 0;
  push output 0;
  push output 0;
  push output 0;
  push output 0;
  push output 0;
  let (state, output) = call deliver((state, output), 10, 1);
  let (state, output) = call deliver((state, output), 0, 0);
  drop state;
  drop output;
}
