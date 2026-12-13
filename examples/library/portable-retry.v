// Retry capture preparation using only the bounds shared by both providers.
pool steps 160 cells 9 slots 0 frames 3 {
  use "variable-retry.vlib";
  use "portable-retry.vlib";

  own fn markMissing(array, array, word marker, word width) returns (array, array)
  prove { grant <= capacity + 2*width + 20, extra_cells <= 2*capacity + width, frames <= 3; } {
    call contract prepareCapture(width);
    match {
      Ready {
        first {
          reserve width;
          match { ready { fill marker; } refused {} }
        }
      }
      Full {}
    }
  }

  // An empty order needs no dispatch entry. Keep a recovery manifest if
  // a provider passes back a nonempty order without scheduling it.
  own fn recordDelivery(array, word units) returns array
  prove { grant <= capacity + 9, extra_cells <= 2*capacity + 1, frames <= 2; } {
    call contract planDelivery(units);
    match {
      Empty {
        if units == 0 {} else {
          reserve 1000;
          match { ready { fill units; } refused {} }
        }
      }
      Scheduled {
        reserve 1;
        match { ready { fill units; } refused {} }
      }
    }
  }

  draw 160;
  array reference;
  push reference 19;
  array samples;
  push samples 41;

  word width = 3;
  let (samples, reference) = call markMissing(reference, samples, 255, 0);
  let (samples, reference) = call markMissing(reference, samples, 255, word width);
  let (samples, reference) = call markMissing(reference, samples, 254, 1);
  drop width;
  drop samples;
  drop reference;

  array manifest;
  let manifest = call recordDelivery(manifest, 0);
  let manifest = call recordDelivery(manifest, 6);
  drop manifest;
}
