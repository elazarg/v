import V2.Variant

open V2 V2.Named V2.Static V2.Scalar.Parse

-- Build the source from a known address, rather than resolving source
-- selectors a second time. Enumerate all four ways to extend the address.
private structure Probe where
  ty : String
  key : String
  path : Fact.Path
  tag : Bool := false

private def probes : Nat → List Probe
  | 0 => [
    ⟨"array", "spare", [], false⟩, ⟨"pending", "width", [], false⟩,
    ⟨"Parcel", "slots", [.snd, .fst], false⟩, ⟨"Parcel", "room", [.snd, .snd], false⟩,
    ⟨"(array | pending)", "left", [.inl], true⟩, ⟨"(array | pending)", "right", [.inr], true⟩]
  | n+1 => (probes n).flatMap fun p => [
    ⟨s!"({p.ty}, unit)", "first." ++ p.key, .fst :: p.path, p.tag⟩,
    ⟨s!"(unit, {p.ty})", "second." ++ p.key, .snd :: p.path, p.tag⟩,
    ⟨s!"({p.ty} | unit)", "left." ++ p.key, .inl :: p.path, p.tag⟩,
    ⟨s!"(unit | {p.ty})", "right." ++ p.key, .inr :: p.path, p.tag⟩]

private def parse (p : Parser α) (src : String) : Except String α := do
  let (a, []) ← Parser.run p (← Scalar.lex src) | throw s!"trailing tokens in {src}"
  return a

private def check (ts : Types) (k : Kind) (src : String) (expected : Option Fact.Clause) : IO Unit := do
  let args : Fields := [("n", .word), ("a", .buffer), ("x", k)]
  let outs : Fields := [("b", .buffer), ("x", k), ("y", .sum .pending .buffer)]
  let got := parse (postconditions ts args outs) ("ensures " ++ src)
  match got, expected with
  | .ok [c], some want => if c == want then return
  | .error _, none => return
  | _, _ => pure ()
  throw (IO.userError s!"{src} on {repr k}: expected {repr expected}, got {repr got}")

def main : IO Unit := do
  let lib ← IO.ofExcept (parse (types []) "
    linear Ticket = (pending, array) measure booked = first.width measure empty = second.spare;
    linear Parcel = (saved, Ticket) measure slots = second.booked measure room = second.empty;")
  let ts := lib.select ["Parcel"]
  let cases := (List.range 4).flatMap probes
  for p in cases do
    let k ← IO.ofExcept (parse (kind ts) p.ty)
    let key := "x." ++ p.key
    let result := Fact.Dir.snd :: .fst :: p.path
    let input := Fact.Dir.snd :: .snd :: .fst :: p.path
    let test := check ts k
    if p.tag then
      test (key ++ " when a.spare >= 7")
        (some ⟨result, none, key, some ⟨[.snd, .fst], 7, "a.spare"⟩⟩)
      test (key ++ " >= 1") none
    else
      let text := key ++ " >= n"
      test text (some ⟨result, some (.ref [.fst]), text, none⟩)
      test key none
    -- Input references and guards can never project through a sum.
    let allowed := !p.path.contains .inl && !p.path.contains .inr
    let bound := "b.spare >= " ++ key
    test bound (if allowed then some ⟨[.fst], some (.ref input), bound, none⟩ else none)
    test ("y.left when " ++ key ++ " >= 3") (if allowed then
      some ⟨[.snd, .snd, .fst, .inl], none, "y.left", some ⟨input, 3, key⟩⟩ else none)

  let parcel ← IO.ofExcept (parse (kind ts) "Parcel")
  for bad in ["x.second.booked >= 1", "x.slots.width >= 1", "x.booked >= 1",
      "x.slots >= 1 when x.room >= 2", "y.left when n >= 1", "x.slots >= 4294967296"] do
    check ts parcel bad none
  IO.println s!"Checked {cases.length} resource paths on results, inputs and guards."
