// A batch is three records and a pair of offsets. Pass the complete
// reservation across the procedure boundary or return both arrays.
proc bookPair(array data, array offsets)
    returns (((pending, pending) | (array, array)) booking) {
  issue data 3;
  match data {
    left {
      issue offsets 2;
      match offsets {
        left {
          pack data offsets as booking;
          left booking (array, array);
        }
        right {
          cancel data;
          pack data offsets as booking;
          right booking (pending, pending);
        }
      }
    }
    right {
      pack data offsets as booking;
      right booking (pending, pending);
    }
  }
}

// The caller transfers the pair to exactly one consumer, publish or releasePair.
proc publish((pending, pending) tickets, word value, word start)
    returns (array data, array offsets) {
  unpack tickets as data offsets;
  fill offsets start;
  fill data value;
}

proc releasePair((pending, pending) tickets) returns (array data, array offsets) {
  unpack tickets as data offsets;
  cancel offsets;
  cancel data;
}

proc appendPair(array data, array offsets, word value, word publishNow) {
  call bookPair(data, offsets) as (booking);
  match booking {
    left {
      if publishNow {
        call publish(booking, value, 0);
      } else {
        call releasePair(booking);
      }
    }
    right { unpack booking as data offsets; }
  }
}

pool {
  array records;
  array index;
  // With seven cells the first call reserves both blocks and releases the
  // tickets. The second call reuses those capacities without resizing.
  call appendPair(records, index, 7, 0);
  call appendPair(records, index, 7, 1);
  drop records;
  drop index;
}
