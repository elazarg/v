pool steps 494 cells 13 slots 0 frames 1 {
  use "suppress.vlib";

  draw 494;
  array data;
  push data 5;
  push data 0;
  push data 3;
  push data 5;
  push data 3;
  push data 9;
  call suppressDuplicates(data);
  drop data;
}
