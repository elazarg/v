// Decimal checksum with an explicit result range. A 32-bit word has at most ten digits.
fn score(word input) returns word steps at_most 130 ensures result <= 15 {
  let x = input;
  let total = 0;
  repeat 10 {
    if x == 0 { break; }
    set total = total + x % 10;
    set x = x / 10;
  }
  return min(total, 15);
}

fn pairScore(word a, word b) returns word steps infer ensures result <= 30 {
  return score(a) + score(b);
}

pool {
  array scores;
  word x = 7;
  set x = pairScore(x, 123);
  push scores x;
  if x > 1 {
    push scores score(999);
  } else {}
  drop scores;
  drop x;
}
