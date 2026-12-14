pool steps 238 cells 13 slots 0 frames 3 {
  use "choose.vlib";

  own fn publish(array, array) returns (array, array)
  prove {
    grant <= 28*capacity + 27, extra_cells <= 0, frames <= 3;
    progress with 0 free_cells;
  } {
    call contract report();
  }

  draw 238;
  array data;
  push data 7;
  push data 18;
  push data 2;
  push data 19;
  push data 2;
  push data 31;
  push data 0;
  array output;
  push output 99;
  let (data, output) = call publish(data, output);
  drop output;
  drop data;
}
