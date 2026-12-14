// Append delivery markers while keeping the source IDs intact.
pool steps 72 cells 8 slots 0 frames 2 {
  use "allowance.vlib";

  own fn recordDelivery(array, array, word count, word marker) returns (array, array)
  prove { grant <= capacity + 2*count + 24, extra_cells <= 2*capacity + count, frames <= 2; } {
    call contract prepareLog(count);
    match {
      Ready {
        call contract openLog();
        // The allowance guarantees room in the existing allocation.
        first {
          reserve count;
          match { ready { fill marker; } refused {} }
        }
      }
      Full { reorder (sources, log) to (log, sources); }
    }
  }

  draw 72;
  array sources;
  push sources 19;
  array log;
  push log 41;

  // Preparing the two marker slots uses all the free cells during the copy.
  word count = 2;
  let (log, sources) = call recordDelivery(sources, log, word count, 255);
  read log 2;
  read sources 0;
  drop count;
  drop log;
  drop sources;
}
