// Advance the odd number used in the square test by two.
fn advance(n) steps infer {
  repeat n { inc; }
}

terminal algorithms steps 1915 frames 1 {
  state a = 0;
  state b = 0;
  state x = 0;
  state y = 0;
  state temp = 0;
  state result = 0;
  state odd = 0;

  start {
    say "Bounded integer algorithms. Type help for commands.";
  }

  on help {
    say "a N and b N set GCD operands up to 1000000. Type gcd to compute.";
    say "fib N computes Fibonacci up to index 30.";
    say "digits N sums the decimal digits of N up to 1000000.";
    say "square N checks for a perfect square up to 10000.";
  }

  on a value {
    if value <= 1000000 {
      set a = value;
      show "a " a;
    } else {
      say "a must be at most 1000000.";
    }
  }

  on b value {
    if value <= 1000000 {
      set b = value;
      show "b " b;
    } else {
      say "b must be at most 1000000.";
    }
  }

  on gcd {
    set x = a;
    set y = b;
    // Euclid finishes within 32 divisions at this input limit.
    repeat 32 {
      if y != 0 {
        set temp = x % y;
        set x = y;
        set y = temp;
      }
    }
    show "gcd " x;
  }

  on fib value {
    if value <= 30 {
      set x = 0;
      set y = 1;
      repeat min(value, 30) {
        set temp = x + y;
        set x = y;
        set y = temp;
      }
      show "fib " x;
    } else {
      say "Fibonacci index must be at most 30.";
    }
  }

  on digits value {
    if value <= 1000000 {
      set x = value;
      set result = 0;
      repeat 7 {
        set result = result + x % 10;
        set x = x / 10;
      }
      show "digit sum " result;
    } else {
      say "Input must be at most 1000000.";
    }
  }

  on square value {
    if value <= 10000 {
      set x = value;
      set odd = 1;
      set result = 0;
      // The first k odd numbers sum to k squared.
      repeat 100 {
        if odd <= x {
          set x = x - odd;
          call advance(2, odd) into odd;
          set result = result + 1;
        }
      }
      if x == 0 {
        show "square root " result;
      } else {
        say "Not a perfect square.";
      }
    } else {
      say "Input must be at most 10000.";
    }
  }
}
