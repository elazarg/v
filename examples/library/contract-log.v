pool steps 107 cells 9 slots 0 frames 4 {
  use "contract-log.vlib";

  own fn releaseBatch(ContractLog) returns (array, array) {
    match { Primary {} Compact {} Refused {} }
  }

  draw 107;
  array samples;
  push samples 20;
  push samples 30;
  push samples 40;
  array log;
  push log 10;

  let result = call recordBatch(log, samples, 4, 2);
  let (log, samples) = call releaseBatch(result);
  drop log;
  drop samples;
}
