// Mark missing samples while preserving the reference channel.
pool steps 128 cells 9 slots 0 frames 3 {
  use "variable-retry.vlib";

  own fn markMissing(array, array, word marker, word width) returns (array, array)
  prove { grant <= capacity + 2*width + 20, extra_cells <= 2*capacity + width; } {
    call prepareCapture(width);
    match {
      Ready { first { reserve width; match { ready { fill marker; } refused {} } } }
      Full {}
    }
  }

  draw 128;
  array reference;
  push reference 19;
  array samples;
  push samples 41;

  word width = 3;
  // Zero leaves the buffer unchanged. The next resize uses the full pool.
  let (samples, reference) = call markMissing(reference, samples, 255, 0);
  let (samples, reference) = call markMissing(reference, samples, 255, word width);
  // There is no space to grow again. The earlier samples still survive.
  let (samples, reference) = call markMissing(reference, samples, 254, 1);

  drop width;
  drop samples;
  drop reference;
}
