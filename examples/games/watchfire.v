// Take the last ember to save the watchfire.
fn remove(n) steps exact 1 + 2*n {
  repeat n { dec; }
}

terminal watchfire steps 44 frames 1 {
  state embers = 13;
  state wind = 0;

  start {
    say "Watchfire";
    say "Take the last ember to win. Enter take 1, take 2, or take 3.";
    say "The wind takes 1 to 3 embers after each of your turns.";
    show "Embers: " embers;
  }

  on take count {
    if count < 1 {
      say "Take at least one ember.";
    } else {
      if count > 3 {
        say "Take at most three embers.";
      } else {
        if count > embers {
          show "Only this many embers remain: " embers;
        } else {
          call remove(min(count, 3), embers) into embers;
          if embers == 0 {
            say "You take the last ember and save the watchfire. You win.";
            stop;
          } else {
            set wind = embers % 4;
            if wind == 0 { set wind = 1; }
            set embers = embers - wind;
            show "The wind takes " wind;
            if embers == 0 {
              say "The wind takes the last ember. You lose.";
              stop;
            } else {
              show "Embers left: " embers;
            }
          }
        }
      }
    }
  }

  on status {
    show "Embers left: " embers;
  }
}
