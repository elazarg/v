import V

open V

namespace Workloads

/-- An open credit gate cannot make a missing cell available. -/
example (op : Linear.Operand 0) : ¬ (Linear.Code.save (a := .array) op).Responsive := by
  intro h
  obtain ⟨_, run⟩ := h #v[] Buffer.empty 0
  have bad := run (fun _ => .ok ()) (fun _ _ => rfl)
  contradiction

section PublicProgress
open Linear Linear.Code

/-- A contract adapter forwards an array and returns normally. Its
    supplier has already paid the inner dispatch. -/
private def forward (spec : Interface 0) (p : Body 0 .array .array)
    (ok : spec.Conforms p) : Body 0 .array .array :=
  ((spec.link p ok.accepts #v[]).seq skip).charge 1

/-- The nested caller in saved_words.py. One check of the adapter's
    public prices on the first body suffices for both. The actual
    storage requirements of the two suppliers can differ. -/
example {inner outer : Interface 0} {p q : Body 0 .array .array}
    (hp : inner.Conforms p) (hq : inner.Conforms q)
    (one : Form.const 1 ∈ inner.progress) (published : outer.progress = some (.const 1))
    (ordinary : outer.amortized = none)
    (prices : outer.Accepts .array .array (forward inner p hp).flow) :
    ∃ a : outer.Conforms (forward inner p hp), ∃ b : outer.Conforms (forward inner q hq),
      PortableAt (k := 0) (outer.link _ a.accepts #v[]) (outer.link _ b.accepts #v[]) (.const 1) := by
  have call := PortableAt.link (k := 0) hp hq one #v[]
  have adapter : PortableAt (forward inner p hp) (forward inner q hq) (.const 1) := by
    have both := (call.seq (.refl (.ofResponsive Responsive.skip))).charge 1
    rw [Form.thenSpace_zero] at both
    exact both
  obtain ⟨a, b⟩ := adapter.publish prices (by simp [published]) (by simp [ordinary])
  exact ⟨a, b, PortableAt.link a b (show Form.const 1 ∈ outer.progress from published) #v[]⟩

end PublicProgress

private def parseLinearPool (steps frames : Nat) (body : String) : IO Pool := do
  let source := s!"pool steps {steps} cells 20 slots 0 frames {frames} " ++ "{" ++ body ++ "}"
  match parsePool source with
  | .ok (_, pool) => return pool
  | .error err => throw (IO.userError s!"could not parse linear test pool: {err}")

private def requireLinearError (label : String) (pool : Pool) : IO Unit := do
  if (Pool.check [] pool).isOk then
    throw (IO.userError s!"expected linear checker error: {label}")

private def requireLinearSuccess (pool : Pool) : IO Unit := do
  if let .error err := Pool.check [] pool then
    throw (IO.userError s!"valid linear test pool rejected: {err}")

private def ticketDecls : String := "
  linear Ticket { Ready(pending); Refused(array); }
  own fn begin(array) returns Ticket {
    reserve 2;
    match {
      ready { wrap Ticket.Ready; }
      refused { wrap Ticket.Refused; }
    }
  }
  own fn abort(Ticket) returns array {
    match { Ready { cancel; } Refused {} }
  }
"

private def fromCheck (r : Except String α) : IO α :=
  match r with
  | .ok x => pure x
  | .error msg => throw (IO.userError msg)

/-- Compare the linked V library and client against the original typed
    actions. Exercise both exit tags, both consumers and a forwarding call. -/
private def compareTickets (p : Pool) : IO Unit := do
  let table ← fromCheck (Borrow.link p)
  let summaries := String.intercalate "\n" table.summaries
  for expected in ["linear Ticket (opaque)", "exits Attempt = Ready(Ticket) | Refused(array)",
      "begin(array, word n) returns Attempt grant at_most capacity + n + 6",
      "acquireThree(array) returns Attempt grant at_most capacity + 10",
      "abort(Ticket) returns array grant at_most 2 extra_cells at_most 0 frames 1"] do
    unless summaries.contains expected do throw (IO.userError s!"missing summary '{expected}'")
  for capacity in [1, 2, 3, 4, 5] do
    let b : Buffer := ⟨#[⟨9, by decide⟩], max 1 capacity, Nat.le_max_left ..⟩
    let s := Store.empty.put "a" (.buffer b) (by decide)
    for space in [0:7] do
      let start := (Owned.reserve 3).run b space
      let ready := start.out.isLeft
      for forward in [false, true] do
        let fn := if forward then "acquireThree" else "begin"
        let args := if forward then [] else [3]
        let t ← fromCheck (Pool.quote [] s (.bindOwner "t" fn "a" (args.map Expr.lit)) table space)
        -- The dispatch precedes reserve. Its refund can pay for the match
        -- and wrapping that follow it, including on the refusal path.
        let dispatch := 1 + forward.toNat
        let tags := if ready then 3 else 2
        unless t.need == dispatch + start.need + (tags - start.give) && t.give == start.give - tags &&
            t.work == start.work + dispatch + tags && t.frames == dispatch &&
            t.after.held == Owned.held start.out && t.after.cells + t.scratch == s.cells + start.peak do
          throw (IO.userError s!"{fn} disagrees with reserve at capacity {capacity}, space {space}")
        for undo in [false, true] do
          let close := if undo then "rollback" else "record"
          let words := if undo then [] else [5]
          let action := if undo then Owned.release else Owned.resolve ⟨5, by decide⟩
          let reference := action.run start.out 0
          let u ← fromCheck (Pool.quote [] t.after (.bindOwner "a" close "t" (words.map Expr.lit)) table 0)
          let [("a", .buffer result)] := u.after.live
            | throw (IO.userError "expected exactly the original array handle")
          let charge := if ready then 4 else 2
          unless result.data == reference.out.data && result.capacity == reference.out.capacity &&
              u.need == charge && u.give == reference.give && u.work == reference.work + charge &&
              u.frames == (if ready then 2 else 1) && u.after.held == 0 && u.scratch == 0 do
            throw (IO.userError s!"{close} disagrees with reference at capacity {capacity}, space {space}")

/-- Two alternatives share the previous type at each level. A checker
    expanding both payloads recursively would visit over a trillion leaves. -/
private def sharedTypes : IO Unit := do
  let levels := List.range 40
  let decls := levels.map fun i =>
    let payload := if i == 0 then "array" else s!"T{i-1}"
    s!"linear T{i} " ++ "{ " ++ s!"A({payload}); B({payload});" ++ " } "
  let wrap := String.join (levels.map fun i => s!"wrap T{i}.B; ")
  let unwrap := String.join (levels.map fun _ => "match { A {} B {} } ")
  let source := String.join decls ++
    "own fn box(array) returns T39 { " ++ wrap ++ " } " ++
    "own fn unbox(T39) returns array { " ++ unwrap ++ " } " ++
    "draw 84; array a; let t = call box(a); let a = call unbox(t); drop a;"
  requireLinearSuccess (← parseLinearPool 84 1 source)

def testLinear : IO Unit := do
  sharedTypes
  for (label, decl) in [
      ("invalid uncalled ownership body",
        "own fn bad(array) returns array { fill 7; }"),
      ("non-exhaustive ownership match",
        "own fn bad(Ticket) returns array { match { Ready { cancel; } } }"),
      ("duplicate ownership match arm",
        "own fn bad(Ticket) returns array { match { Ready { cancel; } Ready { cancel; } Refused {} } }"),
      ("incompatible ownership states at a match join",
        "own fn bad(array) returns array { reserve 2; match { ready {} refused {} } }"),
      ("wrong constructor payload",
        "own fn bad(array) returns Ticket { wrap Ticket.Ready; }")] do
    requireLinearError label (← parseLinearPool 60 2 (ticketDecls ++ decl))

  for (label, body) in [
      ("nominally different wrappers",
        "linear A { Box(array); } linear B { Box(array); } own fn bad(A) returns B {}"),
      ("duplicate tag", "linear A { Box(array); Box(array); }"),
      ("unknown payload", "linear A { Box(B); }"),
      ("recursive payload", "linear A { Loop(A); }"),
      ("built-in name", "linear pending { Box(array); }"),
      ("oversized word", "own fn bad(array) returns reservation { reserve 4294967296; }"),
      ("unknown argument", "own fn bad(array) returns reservation { reserve x; }"),
      ("unresolved call", "own fn bad(array) returns array { call bad(); }"),
      ("drop zero-credit owner", "linear A { Box(array); } own fn box(array) returns A { wrap A.Box; } draw 9; array a; let b = call box(a); drop b;")] do
    requireLinearError label (← parseLinearPool 60 2 body)
  let start := ticketDecls ++ "draw 60; array a; let ticket = call begin(a); "
  let finish := "let a = call abort(ticket); drop a; "
  requireLinearSuccess (← parseLinearPool 60 2 (start ++ finish))
  for (label, operations) in [
      ("array use after ownership transfer", "push a 1; " ++ finish),
      ("obligation stranded at pool exit", ""),
      ("dropping an unresolved obligation", "drop ticket;"),
      ("resolving an obligation twice", finish ++ "let b = call abort(ticket); drop b;"),
      ("owner result conflicts with a live handle",
        "array b; let b = call abort(ticket); drop b;")] do
    requireLinearError label (← parseLinearPool 60 2 (start ++ operations))
  -- The pool spends nine steps overall, but cannot spend the two credits
  -- returned by abort until it has paid the call and match.
  let exact := ticketDecls ++ "draw 10; array a; let ticket = call begin(a); " ++ finish
  requireLinearSuccess (← parseLinearPool 10 1 exact)
  requireLinearError "a grant cannot include its own refund"
    (← parseLinearPool 9 1 (exact.replace "draw 10" "draw 9"))
  let underfunded := ticketDecls ++ "draw 1; array a; let ticket = call begin(a); " ++ finish
  requireLinearError "insufficient liquid credits for owned call" (← parseLinearPool 1 2 underfunded)
  requireLinearError "owned call needs a frame" (← parseLinearPool 60 0 (start ++ finish))

  let fallbackStart := ticketDecls ++ "
    fn grow(mut array buf, word x) steps infer {
      try reserve buf else return;
      push buf x;
    }
    draw 60;
    array a;
    call grow(a, 1) else {
  "
  let fallbackEnd := "}; drop a;"
  requireLinearSuccess (← parseLinearPool 60 2 (fallbackStart ++ fallbackEnd))
  for (label, operations) in [
      ("unknown owner call in an untaken fallback", "let a = call missing(a);"),
      ("wrong owner call arity in an untaken fallback", "let a = call begin(a, 2);")] do
    requireLinearError label (← parseLinearPool 60 2 (fallbackStart ++ operations ++ fallbackEnd))

  let (_, driver) ← Library.load "examples/tickets.v"
  let .pool imported := driver | throw (IO.userError "expected a pool in examples/tickets.v")
  requireLinearSuccess imported
  compareTickets imported
  requireLinearError "nested calls require a second frame" { imported with frames := 1 }
  for (label, declaration) in [
      ("constructing an imported linear type",
        "own fn forge(pending) returns Ticket { wrap Ticket.Run; }"),
      ("matching an imported linear type",
        "own fn unpack(Ticket) returns array { match { Run { cancel; } } }"),
      ("forging a public exit",
        "own fn refuse(array) returns Attempt { wrap Attempt.Refused; }")] do
    let parsed ← parseLinearPool 60 2 declaration
    requireLinearError label { imported with owners := imported.owners ++ parsed.owners }

end Workloads
