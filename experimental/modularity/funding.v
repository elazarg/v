// The compared prepare contract allows capacity + width + 11 = 20 credits.
// Allocation and push consume three before the call.
pool steps 23 cells 11 slots 0 frames 2 {
  use "adapter.vlib";
  own fn recover(Room) returns array {
    match { Reserved {} Full {} }
  }
  draw 23;
  array a;
  push a 9;
  let request = call prepare(a, 8);
  let a = call recover(request);
  drop a;
}
