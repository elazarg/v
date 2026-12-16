import V.Stream

namespace V.Borrow.Stream

/-- The one-tick literal guard has exactly its old receipt and preview. -/
theorem Step.branch_immediate (read : Digit k → Word) (lit : Word) (body : Step k) :
    Step.branch (.eqLit read lit) body .skip = Step.whenEq read lit body := by
  simp only [Step.branch, Step.whenEq, Step.skip, Condition.eqLit, Timed.full, Nat.max_zero]
  congr 1 <;> funext x s <;> split <;> simp_all

/-- Resolved syntax of a loop over a read-only input. Expressions have
    already been scope checked. A sequence represents its join once. -/
inductive Block (k : Nat) where
  | skip
  | assign (i : Fin k) {cost : Nat} (read : Digit k → Timed Word cost)
  | emit {cost : Nat} (read : Digit k → Timed Word cost)
  | branch (test : Condition (Digit k)) (yes no : Block k)
  | seq (first second : Block k)

namespace Block
variable {k : Nat}

def lower : Block k → Step k
  | .skip => .skip
  | .assign i read => .assign i read
  | .emit read => .emit read
  | .branch t a b => .branch t a.lower b.lower
  | .seq a b => .seq a.lower b.lower

/-- Independent interpretation of the resolved operations, including
    allocation and both charges. It uses plain arrays and counters.
    Only the already checked word evaluators are shared with lowering. -/
structure Model (k : Nat) where
  vars : Vector Word k
  data : Array Word
  capacity : Nat
  peak : Nat
  plan : Nat
  write : Nat

def Model.tick (s : Model k) (n : Nat) : Model k :=
  {s with plan := s.plan + n, write := s.write + n}

def eval (x : Word) (s : Model k) : Block k → Model k
  | .skip => s
  | .assign i read =>
    let value := read ⟨x, s.vars⟩
    { s.tick (value.spent + 1) with vars := s.vars.set i.val value.val i.isLt }
  | .emit read =>
    let value := read ⟨x, s.vars⟩
    let grows := s.data.size = s.capacity
    let cap := if grows then max 1 (2 * s.capacity) else s.capacity
    let live := if grows then cap + s.capacity else cap
    let work := if grows then 1 + s.data.size + 1 else 1
    { s with data := s.data.push value.val, capacity := cap, peak := max s.peak live,
             plan := s.plan + value.spent + 1, write := s.write + value.spent + work }
  | .branch t a b =>
    let test := t.run ⟨x, s.vars⟩
    if test.val then a.eval x (s.tick test.spent) else b.eval x (s.tick test.spent)
  | .seq a b => b.eval x (a.eval x s)

def observe (s : State k) : Model k :=
  ⟨s.vars, s.dst.data, s.dst.capacity, s.peak, s.plan, s.write⟩

theorem adequate (b : Block k) (x : Word) (s : State k) :
    observe (b.lower.run x s) = b.eval x (observe s) := by
  induction b generalizing s with
  | skip | assign => rfl
  | emit =>
    by_cases h : s.dst.data.size = s.dst.capacity <;>
      simp [observe, lower, Step.emit, eval, Buffer.push, h]
  | seq a b left right =>
    rw [lower, Step.seq, eval]
    exact (right _).trans (by rw [left])
  | branch t a b left right =>
    simp only [lower, Step.branch, eval, observe]
    split <;> rename_i h <;> simp only [h, ↓reduceIte]
    · exact left (s.tick (t.run ⟨x, s.vars⟩).spent)
    · exact right (s.tick (t.run ⟨x, s.vars⟩).spent)

def interpret (b : Block k) (xs : List Word) (s : Model k) :=
  xs.foldl (fun v x => b.eval x (v.tick 1)) s

theorem scan_adequate (b : Block k) (xs : List Word) (s : State k) :
    observe (b.lower.scan s xs) = b.interpret xs (observe s) := by
  unfold interpret
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [Step.scan, List.foldl_cons, ih, adequate]
    rfl

def Model.view (s : Model k) : View k :=
  ⟨s.vars, s.data.size, s.capacity, s.peak, s.plan⟩

theorem forecast_adequate (b : Block k) (xs : List Word) (s : State k) :
    b.lower.forecast s.view xs = (b.interpret xs (observe s)).view := by
  rw [← Step.scan_agrees, ← scan_adequate]
  rfl

end Block
end V.Borrow.Stream
