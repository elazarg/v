// A short strip finishes while the long strip is paused. Switching off
// returns both arrays without visiting any further lamps.
pool steps 102 cells 9 slots 0 frames 2 {
  use "lights.vlib";
  draw 102;
  array front;
  push front 5;
  push front 80;
  push front 60;
  array back;
  push back 30;
  let lights = call powerOn(front, back);
  let lights = call pulse(lights, 10);
  let lights = call pulse(lights, 20);
  let (front, back) = call powerOff(lights);
  read front 2;
  read back 0;
  drop front;
  drop back;
}
