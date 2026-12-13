// Relay a telemetry block while retaining the original readings for audit.
pool steps 65 cells 12 slots 0 frames 3 {
  use "relay.vlib";

  draw 65;
  array readings;
  push readings 8;
  push readings 4294967295;
  push readings 3;
  array outbound;
  push outbound 40;
  array acknowledged;
  push acknowledged 5;
  push acknowledged 9;
  word offset = 2;

  let result = call relaySamples(outbound, readings, word offset);
  let (outbound, readings) = call collectRelay(result);

  // If the packet still contains only its header, the copy was refused.
  // Release the acknowledged packet before trying the same block again.
  drop acknowledged;
  if len(outbound) == 1 {
    let result = call relaySamples(outbound, readings, word offset);
    let (outbound, readings) = call collectRelay(result);
  } else {};

  drop offset;
  drop outbound;
  drop readings;
}
