// The caller has no access to the private constructor of Ticket.
pool steps 64 cells 4 slots 0 frames 3 {
  use "booking.vlib";
  exits Room { Reserved(array); Full(array); }

  own fn prepare(array, word width) returns Room
  prove {
    progress with 0 free_cells;
    grant <= capacity + width + 11, extra_cells <= 2*capacity + width, frames <= 2;
    on Reserved spare >= width;
  } {
    call contract order(width);
    match {
      Ready { call contract releaseTicket(); wrap Room.Reserved; }
      Refused { wrap Room.Full; }
    }
  }

  own fn install(array, word width, word value) returns array
  prove { grant <= capacity + 2*width + 16, extra_cells <= 2*capacity + width, frames <= 3; } {
    call contract prepare(width);
    match {
      Reserved { reserve width; match { ready { fill value; } refused {} } }
      Full {}
    }
  }

  draw 64;
  array a;
  push a 9;
  let a = call install(a, 1, 8);
  // The remaining cell now belongs to another owner. Growth will be refused.
  array b;
  let a = call install(a, 1, 7);
  drop a;
  drop b;
}
