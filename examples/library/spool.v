// Queue a print run for three recipients. Release the original now,
// leave the archive pending, and cancel the extra copy.
pool steps 51 cells 9 slots 0 frames 3 {
  use "tickets.vlib";

  linear PrintRun { Copies(Attempt, (Attempt, Attempt)); }

  own fn stage(array, (array, array), word count) returns PrintRun {
    first { call begin(count); }
    second {
      first { call begin(count); }
      second { call begin(count); }
    }
    wrap PrintRun.Copies;
  }

  own fn publish(Attempt, word page) returns array {
    match { Ready { call commit(page); } Refused {} }
  }

  own fn retract(Attempt) returns array {
    match { Ready { call abort(); } Refused {} }
  }

  own fn releaseOriginal(PrintRun, word page) returns (array, (Attempt, Attempt)) {
    match { Copies { first { call publish(page); } } }
  }

  draw 51;
  array original;
  array archive;
  array spare;
  let run = call stage(original, (archive, spare), 2);
  let (original, (archive, spare)) = call releaseOriginal(run, 42);
  read original 0;
  drop original;
  let spare = call retract(spare);
  drop spare;
  let archive = call publish(archive, 42);
  read archive 1;
  drop archive;
}
