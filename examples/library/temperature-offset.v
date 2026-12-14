pool steps 50 cells 4 slots 0 frames 1 {
  use "temperature-offset.vlib";

  draw 50;
  array history;
  push history 4294967294;
  push history 18;
  call calibrateSamples(history, 3);
  drop history;

  array latest;
  push latest 18;
  let latest = call updateLatest(latest, 21, 3);
  word threshold = offsetTemperature(25, 3);
  drop threshold;
  drop latest;
}
