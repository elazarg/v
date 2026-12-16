use "../lib/framing.vlib";

pool {
  array wire;
  array payload;
  push payload 42;
  push payload 0;
  push payload 7;
  word size = 0;
  call stuffFrame(wire, payload) into size upto 8 {
    push payload size;
  } else {
    push payload 99;
  }
  drop wire;
  drop payload;
  drop size;
}
