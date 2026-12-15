pool steps 5000 cells 17 slots 0 frames 3 {
  use "deframe.vlib";

  // A closed client for one record. Keep the output and state visible
  // after handling the final delimiter, without any host I/O.
  own fn deliver(array, (array, array), word event) returns (array, (array, array)) {
    call contract deframe(event);
    match { Read {} Write {} Reject {} End {} }
  }

  draw 5000;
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
  array body;
  push body 0;
  push body 0;
  push body 0;
  push body 0;
  let (state, (output, body)) = call deliver((state, (output, body)), 2);
  let (state, (output, body)) = call deliver((state, (output, body)), 65);
  let (state, (output, body)) = call deliver((state, (output, body)), 2);
  let (state, (output, body)) = call deliver((state, (output, body)), 66);
  let (state, (output, body)) = call deliver((state, (output, body)), 0);
  drop state;
  drop output;
  drop body;
}
