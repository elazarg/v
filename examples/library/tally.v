// Tally qualifying plays from two sorted score logs.
pool steps 192 cells 17 slots 0 frames 1 {
  fn first(mut array values, word fallback) returns word steps infer {
    for value in values { return value; }
    return fallback;
  }

  fn tally(mut array report, array home, array away, word minimum, word previous) steps infer {
    let count = 0;
    let points = previous;
    for h in home, a in away prefer h <= a as score {
      set count = count + (score >= minimum);
      set points = points + select(score >= minimum, score, 0);
    }
    commit report(count, points);
  }

  draw 192;
  array home;
  push home 2;
  push home 4;
  push home 7;
  array away;
  push away 6;
  push away 8;
  array rules;
  push rules 4;
  array report;
  push report 0;
  push report 0;
  push report 9001; // Match identifier. Tally updates only the first two fields.

  word status = 0;
  call first(rules, 0) then word minimum {
    if minimum == 0 { set minimum = 1; } else {};
    call tally(report, home, away, word minimum, 0) then {
      set status = 1;
    } else {
      set status = 2;
    };
    drop minimum;
  };
  drop rules;

  if status == 1 {
    queue announcements;
    call first(report, 0) then push announcements { pop announcements; };
    drop announcements;
  } else {};

  drop status;
  drop report;
  drop home;
  drop away;
}
