pool steps 2700 cells 9 slots 0 frames 1 {
  use "table.vlib";
  own fn init(array) returns array {
    reserve 8;
    match { ready { fill 0; } refused {} }
  }
  draw 2700;
  array table;
  let table = call init(table);
  write table 0 4080;
  write table 1 2147483696;
  write table 6 4660;
  write table 7 22136;

  call opA(table, 4096, 24);
  call opB(table, 4096, 0);
  drop table;
}
