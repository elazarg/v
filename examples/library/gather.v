pool steps 331 cells 17 slots 0 frames 1 {
  use "gather.vlib";
  draw 331;

  array table;
  push table 31;
  push table 47;
  push table 83;
  array offsets;
  push offsets 2;
  push offsets 0;
  push offsets 9;
  push offsets 1;
  array dst;
  push dst 0;
  push dst 0;
  push dst 0;
  push dst 0;

  call gather(dst, offsets, table);
  drop dst;
  drop offsets;
  drop table;
}
