pool steps 128 cells 7 slots 0 frames 4 {
  use "paired-booking.vlib";

  exits BatchRoom { Ready(array, array); Full(array, array); }

  own fn preparePair(array, array, word records, word offsets) returns BatchRoom
  prove {
    progress with 0 free_cells;
    grant <= 4*capacity + 2*records + offsets + 33, extra_cells <= 8*capacity + 3*records + offsets, frames <= 3;
    on Ready spare first >= records;
    on Ready spare second >= offsets;
  } {
    call contract bookPair(records, offsets);
    match {
      Booked { call contract openPair(); wrap BatchRoom.Ready; }
      Full { wrap BatchRoom.Full; }
    }
  }

  own fn appendPair(array, array, word records, word offsets) returns (array, array)
  prove {
    progress with 0 free_cells;
    grant <= 4*capacity + 3*records + 2*offsets + 50, extra_cells <= 8*capacity + 3*records + offsets, frames <= 4;
  } {
    call contract preparePair(records, offsets);
    match {
      Ready {
        second { reserve offsets; match { ready { fill 0; } refused {} } }
        // Preserve the booked record space in the analysis before the next write.
        checkpoint spare first >= records;
        first { reserve records; match { ready { fill 7; } refused {} } }
      }
      Full {}
    }
  }

  draw 128;
  array data;
  array index;
  let (data, index) = call appendPair(data, index, 3, 2);
  drop data;
  drop index;
}
