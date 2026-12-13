// Debit one validation stamp. If a card is still active, credit two stamps.
// A zero result routes the purchase to new-card issuance.
fn validatePurchase(n) steps at_most ifzero(2, 4) frames 0 spent ifzero(2, 4) {
  dec;
  ifzero {} else { inc; inc; }
}

fn postPurchase(n) steps exact 6 frames 1 {
  call validatePurchase;
  ifzero { inc; inc; } else {}
}

fn postBatch(n) steps exact 1 + 8*n frames 2 {
  repeat n { call postPurchase; }
}

fn spendStamps(n) steps exact 1 + 2*n frames 0 {
  repeat n { dec; }
}

terminal loyalty steps 91 frames 3 {
  state stamps = 0;
  state rewards = 0;

  start {
    say "Loyalty counter. Type help for commands.";
  }

  on help {
    say "purchase posts one purchase. batch N posts up to 10 purchases.";
    say "A purchase starts a new card with two stamps or adds one to an active card.";
    say "redeem exchanges five stamps for one reward. status shows your totals.";
  }

  on purchase {
    call postPurchase(0, stamps) into stamps;
    show "Stamps: " stamps;
  }

  on batch count {
    if count <= 10 {
      call postBatch(min(count, 10), stamps) into stamps;
      show "Stamps: " stamps;
    } else {
      say "Post at most 10 purchases at a time.";
    }
  }

  on redeem {
    if stamps >= 5 {
      call spendStamps(5, stamps) into stamps;
      set rewards = rewards + 1;
      show "Stamps: " stamps;
      show "Rewards: " rewards;
    } else {
      say "You need five stamps to redeem a reward.";
    }
  }

  on status {
    show "Stamps: " stamps;
    show "Rewards: " rewards;
  }
}
