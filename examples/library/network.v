pool steps 300 cells 7 slots 0 frames 2 {
  use "network.vlib";
  draw 300;
  array data;
  push data 9;
  push data 4;
  call sortPrefix3(data);
  push data 1;
  push data 7;
  call sortPrefix3(data);
  drop data;
}
