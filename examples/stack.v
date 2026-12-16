use "lib/stack-replace.vlib";

// Four cells cover the array header, two entries and the caller's
// result cell. The exchange runs with no free cells.
pool steps 35 cells 4 frames 2 delivers ([4,31], [8]) {
  array slots;
  push slots 4;
  push slots 8;
  call asStack(slots);
  word item = 0;
  call replaceTop(slots, item, 31);
  match slots { left {} right {} }
  call stackItems(slots);
  drop slots;
  array result;
  push result item;
  drop item;
  drop result;
}
