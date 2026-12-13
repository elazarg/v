// Fold ASCII letters to uppercase, one keypress at a time. Allow the
// owner to stop editing without walking the rest of the label.
pool steps 58 cells 7 slots 0 frames 1 {
  exits Edit { Typing(walk); Closed(array); }

  own fn edit(array) returns Edit {
    start;
    match { ready { wrap Edit.Typing; } refused { wrap Edit.Closed; } }
  }

  own fn uppercase(Edit) returns Edit {
    match {
      Typing {
        advance ch = select((97 <= ch) * (ch <= 122), ch - 32, ch);
        match { yielded { wrap Edit.Typing; } done { wrap Edit.Closed; } }
      }
      Closed { wrap Edit.Closed; }
    }
  }

  own fn stopEdit(Edit) returns array {
    match { Typing { cancel; } Closed {} }
  }

  draw 58;
  array label;
  push label 97;
  push label 45;
  push label 98;
  let session = call edit(label);
  let session = call uppercase(session);
  let session = call uppercase(session);
  let label = call stopEdit(session);
  drop label;
}
