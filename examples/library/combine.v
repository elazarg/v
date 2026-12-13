pool steps 176 cells 19 slots 0 frames 1 {
  use "combine.vlib";
  draw 176;
  array left;
  push left 2;
  push left 4;
  array right;
  push right 1;
  push right 4;
  push right 5;
  array merged;
  call merge(merged, left, right);
  drop merged;
  drop left;
  drop right;

  array sensorEvents;
  push sensorEvents 21;
  push sensorEvents 13;
  push sensorEvents 25;
  array timerEvents;
  push timerEvents 31;
  push timerEvents 22;
  push timerEvents 34;
  array wire;
  array checksums;
  call schedule(wire, sensorEvents, timerEvents, 100) then push checksums;
  read wire 0;
  read wire 1;
  read checksums 0;
  drop wire;
  drop checksums;
  drop sensorEvents;
  drop timerEvents;
}
