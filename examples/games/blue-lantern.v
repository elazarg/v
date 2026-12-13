// Recover two samples and return to the hatch before your air runs out.
fn breathe(n) steps exact 1 + 2*n {
  repeat n { dec; }
}

terminal blue_lantern steps 65 frames 1 {
  state air = 7;
  state charge = 1;
  state site = 0;
  state kelp = 0;
  state vent = 0;
  state target = 0;
  state cost = 0;

  start {
    say "Blue Lantern";
    say "Collect samples at the kelp (1) and vent (2), then return to the hatch (0).";
    say "Use go 0, go 1, or go 2 to swim to a site.";
    say "Hatch to kelp costs 2 air, kelp to vent 3, vent to hatch 4, in either direction.";
    say "Use go 3, go 4, or go 5 to jet to the hatch, kelp, or vent for 1 air.";
    say "You have 7 air and one jet charge. Reaching 0 air loses. Enter status to check supplies.";
  }

  on go route {
    if route >= 6 {
      say "Choose a route from 0 to 5.";
    } else {
      set target = route % 3;
      if target == site {
        say "You are already there.";
      } else {
        if route >= 3 {
          if charge == 0 {
            set cost = 0;
            say "No jet charge remains. Choose a swimming route.";
          } else {
            set charge = 0;
            set cost = 1;
          }
        } else {
          set cost = 4;
          if site + target == 1 { set cost = 2; }
          if site + target == 3 { set cost = 3; }
        }
        if cost != 0 {
          call breathe(min(cost, 4), air) into air;
          show "Air left: " air;
          if air == 0 {
            say "Your air runs out before you arrive. You lose.";
            stop;
          } else {
            set site = target;
            if site == 0 {
              if kelp + vent == 2 {
                say "Back at the hatch with both samples. You win.";
                stop;
              } else {
                say "At the hatch. You still need both samples. The air tank has no refill.";
              }
            } else {
              if site == 1 {
                if kelp == 0 {
                  set kelp = 1;
                  say "You collect the kelp sample.";
                } else {
                  say "At the kelp. You already have its sample.";
                }
              } else {
                if vent == 0 {
                  set vent = 1;
                  say "You collect the vent sample.";
                } else {
                  say "At the vent. You already have its sample.";
                }
              }
            }
          }
        }
      }
    }
  }

  on status {
    show "Site (0 hatch, 1 kelp, 2 vent): " site;
    show "Air left: " air;
    show "Jet charges: " charge;
    show "Samples collected: " (kelp + vent);
  }
}
