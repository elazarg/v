// A closed run. Switch on in low light, retain state in the gap,
// then turn off on a sensor fault. Inspect the final command bytes.
pool steps 300 cells 9 slots 0 frames 3 {
  use "indicator.vlib";

  own fn deliver(array, array, word event) returns (array, array) {
    call contract indicator(event);
    match { Read {} Write {} Reject {} End {} }
  }

  draw 300;
  array state;
  push state 0;
  push state 0;
  push state 0;
  push state 0;
  array output;
  push output 0;
  push output 0;
  let (state, output) = call deliver((state, output), 30);
  let (state, output) = call deliver((state, output), 40);
  let (state, output) = call deliver((state, output), 255);
  drop state;
  drop output;
}
