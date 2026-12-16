pool steps 1000 cells 7 slots 0 frames 1 {
  use "score.vlib";
  draw 1000;
  word combined = pairScore(41, 99);
  drop combined;
  array data;
  push data 0;
  push data 41;
  push data 4294967295;
  call scoreAll(data, 0);
  drop data;
}
