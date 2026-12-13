pool steps 70 cells 9 slots 0 frames 3 {
  use "log-policy.vlib";

  own fn releaseLog(Logged) returns (array, array) {
    match { Primary {} Compact {} Refused {} }
  }

  draw 70;
  array samples;
  push samples 20;
  push samples 30;
  push samples 40;
  array log;
  push log 10;

  let receipt = call recordBlock(log, samples, 4, 2);
  let (log, samples) = call releaseLog(receipt);
  drop log;
  drop samples;
}
