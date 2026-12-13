// Spend one checked decrement per unit, saturating the register at zero.
fn debit(n) steps infer {
  repeat n { dec; }
}

terminal calculator steps 35 frames 1 {
  state total = 0;
  state memory = 0;
  state previous = 0;
  state undoReady = 0;

  start {
    say "Calculator starts at zero. Type help for commands.";
  }

  on help {
    say "add N, mul N, take5, compound N";
    say "store, recall, undo, reset, status, quit";
    say "compound applies (total + N) * 2 four times.";
  }

  on add amount {
    set previous = total;
    set undoReady = 1;
    set total = total + amount;
    show "total " total;
  }

  on mul amount {
    set previous = total;
    set undoReady = 1;
    set total = total * amount;
    show "total " total;
  }

  on take5 {
    set previous = total;
    set undoReady = 1;
    call debit(5, total) into total;
    show "total " total;
  }

  on compound amount {
    set previous = total;
    set undoReady = 1;
    repeat 4 {
      set total = (total + amount) * 2;
    }
    show "total " total;
  }

  on store {
    set memory = total;
    show "memory " memory;
  }

  on recall {
    set previous = total;
    set undoReady = 1;
    set total = memory;
    show "total " total;
  }

  on undo {
    if undoReady == 1 {
      set total = previous;
      set undoReady = 0;
      show "total " total;
    } else {
      say "Nothing to undo.";
    }
  }

  on reset {
    set previous = total;
    set undoReady = 1;
    set total = 0;
    show "total " total;
  }

  on status {
    show "total " total;
    show "memory " memory;
  }
}
