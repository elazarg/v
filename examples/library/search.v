pool steps 655 cells 16 slots 0 frames 3 {
  use "search.vlib";

  draw 655;
  array sorted;
  push sorted 0;
  push sorted 2;
  push sorted 2;
  push sorted 4294967295;
  queue answers;

  // The two searches give the endpoints of the equal range for 2.
  call bisect_left(sorted, 2) then push answers;
  pop answers;
  call bisect_right(sorted, 2) then push answers;
  pop answers;
  call closed_interval_count(sorted, 1, 2) then push answers;
  pop answers;
  call contains_key(sorted, 2147483648) then push answers;
  pop answers;
  call has_exactly(sorted, 2, 2) then push answers;
  pop answers;
  drop answers;

  call insort_right(sorted, 2);
  array incoming;
  push incoming 2147483648;
  push incoming 0;
  push incoming 1;
  call insert_batch(sorted, incoming);
  drop incoming;
  drop sorted;
}
