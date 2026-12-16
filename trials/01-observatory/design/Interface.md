# Roster library

The library assigns one of 32 slots per application. Bit i denotes slot i, counting from zero at the least significant bit. All masks are unsigned 32-bit words.

```v
linear Roster = (saved, array) measure slack = second.spare;

proc start(saved free, array awards) returns (Roster roster)
    budget steps s + 1 cells 2*s + 0 frames 1 growth 0
    ensures roster.slack >= awards.spare

proc assign(Roster roster, word acceptable)
    budget steps s + 310 cells 2*s + 4 frames 1 growth 1

proc finish(Roster roster) returns (saved free, array awards)
    budget steps s + 1 cells 2*s + 0 frames 1 growth 0
    ensures awards.spare >= roster.slack
```

These are the complete public declarations with bodies omitted. Only the provider opens or seals a Roster. The size parameter and ceilings follow the procedure rules in `guide/Pool.md`. Dispatch is included. Account for evaluating the client's word expressions separately.

## Intended behavior on a funded call

- `start` takes ownership of an available-slot mask and an array of previous awards, retaining both unchanged inside the roster.
- `assign` consumes and returns the roster. It appends the **one-bit mask** for the lowest numbered slot both free and acceptable, clearing just that bit from the free mask. If none qualify it appends zero and leaves the mask unchanged.
- `finish` returns the current mask and array as separate owners.

The intended providers drop no arrays internally. The public checks above cover resources and the two spare-capacity clauses. Array values, mask updates and drop history are additional behavioral specifications.
