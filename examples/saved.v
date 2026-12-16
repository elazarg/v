// Carry one saved word through both outcomes of a reservation.
fn commit(((pending | buffer), saved)) {
  dist;
  match {
    left { fillSaved; }
    right {
      second { release; }
      ununit;
    }
  }
}

fn main() {
  new;
  unit;
  second { save 7; }
  first { reserve 2; }
  call commit;
  drop;
}
