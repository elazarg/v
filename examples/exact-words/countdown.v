pool steps 128 cells 7 slots 0 frames 1 {
  use "compact.vlib";
  fn transformAll(mut array data, word x) steps infer {
    for i in 0 .. len(data) {
      load data[i] into x;
      store data[i] remaining(x);
    }
  }
  draw 128;
  array data;
  push data 0;
  push data 1;
  push data 4294967295;
  call transformAll(data, 0);
  drop data;
}
