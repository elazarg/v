pool steps 1024 cells 32 slots 0 frames 1 {
  use "histogram.vlib";

  draw 1024;
  array totals;
  push totals 4294967290;
  push totals 11;
  push totals 8;
  push totals 12;

  array ids;
  push ids 0;
  push ids 1;
  push ids 4294967295;
  push ids 0;
  push ids 2;
  push ids 3;
  array amounts;
  push amounts 3;
  push amounts 0;
  push amounts 90;
  push amounts 10;
  push amounts 5;

  // Accept four pairs, including the zero increment, and saturate bucket zero.
  call weightedHistogram(totals, ids, amounts);
  drop ids;
  drop amounts;

  array shortIds;
  push shortIds 3;
  array longAmounts;
  push longAmounts 1;
  push longAmounts 99;

  // Accept one pair. Ignore the unmatched amount.
  call weightedHistogram(totals, shortIds, longAmounts);
  drop longAmounts;

  // An empty amount list yields zero accepted pairs.
  array empty;
  call weightedHistogram(totals, shortIds, empty);
  drop empty;
  drop shortIds;
  drop totals;
}
