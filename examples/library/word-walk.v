// Apply two commands with each walk, then return the partly edited buffers.
pool steps 118 cells 7 slots 0 frames 2 {
  use "word-walk.vlib";

  linear BuiltinWalk { Live(walk); Idle(array); }

  own fn startBuiltinWalk(array) returns BuiltinWalk
  prove { grant <= 5, extra_cells <= 1, frames <= 1; } {
    start;
    match { ready { wrap BuiltinWalk.Live; } refused { wrap BuiltinWalk.Idle; } }
  }

  own fn advanceBuiltinWalk(BuiltinWalk, word delta) returns BuiltinWalk
  prove { grant <= 11, extra_cells <= 0, frames <= 1; } {
    match {
      Live {
        advance value = value + delta;
        match { yielded { wrap BuiltinWalk.Live; } done { wrap BuiltinWalk.Idle; } }
      }
      Idle { wrap BuiltinWalk.Idle; }
    }
  }

  own fn finishBuiltinWalk(BuiltinWalk) returns array
  prove { grant <= 2, extra_cells <= 0, frames <= 1; } {
    match { Live { cancel; } Idle {} }
  }

  draw 118;
  array data;
  push data 4294967295;
  push data 7;
  push data 23;
  let paused = call startWordWalk(data);
  let paused = call advanceWordWalk(paused, 2);
  let paused = call advanceWordWalk(paused, 19);
  let data = call finishWordWalk(paused);
  drop data;

  array builtin;
  push builtin 4294967295;
  push builtin 7;
  push builtin 23;
  let paused = call startBuiltinWalk(builtin);
  let paused = call advanceBuiltinWalk(paused, 2);
  let paused = call advanceBuiltinWalk(paused, 19);
  let builtin = call finishBuiltinWalk(paused);
  drop builtin;
}
