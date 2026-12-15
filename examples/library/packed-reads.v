// Decode independent [reading, delta] pairs in place, leaving a partial tail alone.
pool steps 1000 cells 32 slots 0 frames 1 {
  fn unpackReadings(mut array data, word pos) returns word steps infer {
    let checksum = 0;
    let secondWord = 0;
    let reading = 0;
    let delta = 0;
    repeat len(data) prove { amortize pos by 2; } {
      // After each decode, use the second visit to checksum its result.
      if secondWord {
        set checksum = checksum + reading;
        set secondWord = 0;
        next;
      }
      if pos > 4294967293 { break; }
      if index last = pos + 1 in data {
        if index first = pos in data {
          load data[first] into reading;
          load data[last] into delta;
          set reading = reading + delta;
          store data[last] reading;
          set pos = pos + 2;
          set secondWord = 1;
          next;
        } else { break; }
      } else { break; }
    }
    return checksum;
  }

  draw 1000;
  array readings;
  push readings 120;
  push readings 3;
  push readings 137;
  push readings 8;
  push readings 152;
  call unpackReadings(readings, 0);
  drop readings;
}
