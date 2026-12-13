// Classify the request now and let the caller choose a fallback width later.
pool steps 93 cells 5 slots 0 frames 3 {
  use "tickets.vlib";

  exits Route { UseFallback(array); UseTicket(Ticket); }

  own fn route(array, word width) returns Route {
    call begin(width);
    match {
      Ready { wrap Route.UseTicket; }
      Refused { wrap Route.UseFallback; }
    }
  }

  own fn forward(Route) returns Route {}

  own fn write(Route, word fallback, word value) returns array {
    match {
      UseTicket { call commit(value); }
      UseFallback {
        call begin(fallback);
        match {
          Ready { call commit(0); }
          Refused {}
        }
      }
    }
  }

  own fn routeAndWrite(array, word width, word fallback, word value) returns array
  prove { when fallback == width grant <= capacity + fallback + 18; } {
    call route(width);
    call forward();
    call write(fallback, value);
  }

  draw 93;
  array a;
  let request = call route(a, 2);
  let request = call forward(request);
  let a = call write(request, 4, 7);
  read a 1;
  drop a;

  array b;
  // With equal widths a refused first attempt rules out a successful retry.
  let b = call routeAndWrite(b, 5, 5, 7);
  let request = call route(b, 5);
  let request = call forward(request);
  let b = call write(request, 4, 7);
  read b 3;
  drop b;

  array c;
  push c 9;
  let c = call routeAndWrite(c, 5, 2, 7);
  read c 2;
  drop c;
}
