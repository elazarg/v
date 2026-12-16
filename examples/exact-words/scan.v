pool steps 512 cells 24 slots 0 frames 2 {
  use "scan.vlib";
  draw 512;
  array data;
  push data 4;
  push data 0;
  push data 1;
  push data 4294967295;
  push data 3;
  array answers;
  call accumulate(data, 8) then push answers;
  drop answers;
  drop data;
}
