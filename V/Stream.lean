import V.Refusal
import V.Borrow
import V.BoundedVisits

namespace V.Borrow.Stream

/-- Read-only inputs are selected from the store after removing the output.
    The size parameter includes the existing output and all readers. -/
def size (inputs : List Buffer) : Nat :=
  (inputs.map fun b => b.data.size).sum

/-- Add the rate for one loop to its input. Repeated scans of the same
    input add, while disjoint inputs share the one total length budget. -/
def charge (rate : Nat) : Nat → List Nat → List Nat
  | 0, [] => [rate]
  | 0, r :: rs => (r + rate) :: rs
  | i+1, [] => 0 :: charge rate i []
  | i+1, r :: rs => r :: charge rate i rs

def bill : List Nat → List Buffer → Nat
  | r :: rs, b :: bs => r * b.data.size + bill rs bs
  | _, _ => 0

theorem bill_charge (i rate : Nat) (rs : List Nat) (bs : List Buffer) :
    bill (charge rate i rs) bs =
      bill rs bs + (bs[i]?.getD Buffer.empty).data.size * rate := by
  induction i generalizing rs bs with
  | zero =>
    cases rs <;> cases bs <;>
      simp [charge, bill, Buffer.empty, Nat.add_mul, Nat.mul_comm rate] <;> omega
  | succ i ih =>
    cases rs <;> cases bs <;>
      simp [charge, bill, Buffer.empty, ih, Nat.add_assoc]

/-- Include a rate of one for potential held by the original destination. -/
def maxRate : List Nat → Nat
  | [] => 1
  | r :: rs => max r (maxRate rs)

theorem bill_le (rs : List Nat) (bs : List Buffer) (len : Nat) :
    bill rs bs + len ≤ maxRate rs * (len + size bs) := by
  induction rs generalizing bs with
  | nil => simp [bill, maxRate]
  | cons r rs ih =>
    cases bs with
    | nil =>
      exact Nat.le_trans (by simpa [bill] using ih [])
        (Nat.mul_le_mul_right _ (Nat.le_max_right r (maxRate rs)))
    | cons b bs =>
      have h := Nat.le_trans (ih bs)
        (Nat.mul_le_mul_right _ (Nat.le_max_right r (maxRate rs)))
      have hr := Nat.mul_le_mul_right b.data.size (Nat.le_max_left r (maxRate rs))
      rw [bill, maxRate, show size (b :: bs) = b.data.size + size bs by simp [size],
          ← Nat.add_assoc, Nat.add_right_comm len, Nat.mul_add]
      omega

structure State (k : Nat) where
  vars : Vector Word k
  dst : Buffer
  peak : Nat
  plan : Nat
  write : Nat

variable {k : Nat}

/-- A dry pass carries only local words and storage counters. -/
structure View (k : Nat) where
  vars : Vector Word k
  len : Nat
  cap : Nat
  peak : Nat
  plan : Nat

def State.view (s : State k) : View k :=
  ⟨s.vars, s.dst.data.size, s.dst.capacity, s.peak, s.plan⟩

def View.tick (s : View k) (cost : Nat) : View k := { s with plan := s.plan + cost }

def View.emit (s : View k) (cost : Nat) : View k :=
  let cap := if s.len = s.cap then max 1 (2*s.cap) else s.cap
  let scratch := if s.len = s.cap then s.cap else 0
  ⟨s.vars, s.len+1, cap, max s.peak (cap + scratch), s.plan + cost + 1⟩

def State.score (s : State k) := s.plan + s.write + s.dst.potential

def State.tick (s : State k) (n : Nat) : State k :=
  { s with plan := s.plan + n, write := s.write + n }

theorem State.tick_score (s : State k) (n : Nat) :
    (s.tick n).score = s.score + 2*n := by
  simp only [tick, score]; omega

/-- A step borrows the current input word by value. It cannot read
    previously emitted data, and all output operations are append-only. -/
structure Step (k : Nat) where
  limit : Nat
  emits : Nat
  run : Word → State k → State k
  safe : ∀ x s, (run x s).score ≤ s.score + limit
  growth : ∀ x s, s.dst.data.size ≤ (run x s).dst.data.size ∧
    (run x s).dst.data.size ≤ s.dst.data.size + emits
  preview : Word → View k → View k
  agrees : ∀ x s, (run x s).view = preview x s.view
  /-- When every possible write already fits, omit the dry run and pay
      only for the actual pass. The allocation stays fixed throughout. -/
  price : Nat
  prepared : ∀ x s, s.dst.data.size + emits ≤ s.dst.capacity →
    (run x s).dst.capacity = s.dst.capacity ∧
    (run x s).peak ≤ max s.peak s.dst.capacity ∧ (run x s).write ≤ s.write + price

namespace Step

def skip : Step k :=
  ⟨0, 0, fun _ s => s, fun _ _ => Nat.le_refl _, fun _ _ => by simp, fun _ v => v,
    fun _ _ => rfl, 0, fun _ _ _ => by simp; omega⟩

def seq (a b : Step k) : Step k where
  price := a.price + b.price
  prepared x s room := by
    obtain ⟨cap, peak, paid⟩ := a.prepared x s (by omega)
    have := a.growth x s
    obtain ⟨cap', peak', paid'⟩ := b.prepared x (a.run x s) (by omega)
    exact ⟨cap'.trans cap, by omega, by omega⟩
  limit := a.limit + b.limit
  emits := a.emits + b.emits
  growth x s := by
    have := a.growth x s
    have := b.growth x (a.run x s)
    omega
  run x s := b.run x (a.run x s)
  preview x v := b.preview x (a.preview x v)
  agrees x s := by simp only [a.agrees, b.agrees]
  safe x s := by
    have := a.safe x s
    have := b.safe x (a.run x s)
    omega

/-- In each pass, use the value and charge from the same evaluation.
    An ordinary stream pays for the dry pass even if allocation fails. -/
def assign (i : Fin k) {cost : Nat} (read : Digit k → Timed Word cost) : Step k where
  price := cost + 1
  prepared x s _ := by
    have paid := (read ⟨x, s.vars⟩).paid
    simp [State.tick]
    omega
  limit := 2 * (cost + 1)
  emits := 0
  growth _ _ := by simp [State.tick]
  run x s :=
    let out := read ⟨x, s.vars⟩
    { s.tick (out.spent + 1) with vars := s.vars.set i.val out.val i.isLt }
  preview x s :=
    let out := read ⟨x, s.vars⟩
    { s.tick (out.spent + 1) with vars := s.vars.set i.val out.val i.isLt }
  agrees _ _ := rfl
  safe x s := by
    have paid := (read ⟨x, s.vars⟩).paid
    simp only [State.tick, State.score]
    omega

def emit {cost : Nat} (read : Digit k → Timed Word cost) : Step k where
  price := cost + 1
  prepared x s room := by
    have spare : s.dst.data.size ≠ s.dst.capacity := by omega
    have paid := (read ⟨x, s.vars⟩).paid
    simp [Buffer.push, spare]
    omega
  limit := 2 * cost + 5
  emits := 1
  growth _ _ := by simp [Buffer.push]; split <;> simp
  run x s :=
    let out := read ⟨x, s.vars⟩
    let edit := s.dst.push out.val
    { s with dst := edit.after, peak := max s.peak (edit.after.capacity + edit.scratch)
             plan := s.plan + out.spent + 1, write := s.write + out.spent + edit.work }
  preview x s := s.emit (read ⟨x, s.vars⟩).spent
  agrees x s := by
    simp only [State.view, View.emit, Buffer.push]
    split <;> simp_all
  safe x s := by
    have paid := (read ⟨x, s.vars⟩).paid
    have := s.dst.push_amortized (read ⟨x, s.vars⟩).val
    dsimp only [State.score] at *
    omega

/-- Both passes see the same item and private frame. The test includes
    control transfer, and only the selected arm pays its actual work. -/
def branch (test : Condition (Digit k)) (yes no : Step k) : Step k where
  run x s :=
    let t := test.run ⟨x, s.vars⟩
    (if t.val then yes else no).run x (s.tick t.spent)
  preview x v :=
    let t := test.run ⟨x, v.vars⟩
    (if t.val then yes else no).preview x (v.tick t.spent)
  agrees x s := by
    let t := test.run ⟨x, s.vars⟩
    exact (if t.val then yes else no).agrees x (s.tick t.spent)
  emits := max yes.emits no.emits
  growth x s := by
    let t := test.run ⟨x, s.vars⟩
    have a := yes.growth x (s.tick t.spent)
    have b := no.growth x (s.tick t.spent)
    simp only [State.tick, t] at *
    split <;> omega
  limit := 2 * test.cost + max yes.limit no.limit
  safe x s := by
    let t := test.run ⟨x, s.vars⟩
    have := t.paid
    have := s.tick_score t.spent
    have := yes.safe x (s.tick t.spent)
    have := no.safe x (s.tick t.spent)
    simp only [t] at *
    split <;> omega
  price := test.cost + max yes.price no.price
  prepared x s room := by
    let t := test.run ⟨x, s.vars⟩
    have := t.paid
    have := yes.prepared x (s.tick t.spent) (by simp only [State.tick]; omega)
    have := no.prepared x (s.tick t.spent) (by simp only [State.tick]; omega)
    simp only [State.tick, t] at *
    split <;> omega

def whenEq (read : Digit k → Word) (value : Word) (step : Step k) : Step k where
  price := 1 + step.price
  prepared x s room := by
    have h := step.prepared x (s.tick 1) room
    simp only [State.tick] at *
    split
    · omega
    · dsimp; omega
  limit := 2 + step.limit
  emits := step.emits
  growth x s := by
    split
    · exact step.growth x (s.tick 1)
    · simp [State.tick]
  run x s := if read ⟨x, s.vars⟩ == value then step.run x (s.tick 1) else s.tick 1
  preview x s := if read ⟨x, s.vars⟩ == value then step.preview x (s.tick 1) else s.tick 1
  agrees x s := by
    simp only [show s.view.vars = s.vars from rfl]
    split
    · exact step.agrees _ _
    · rfl
  safe x s := by
    have := step.safe x (s.tick 1)
    have := s.tick_score 1
    split <;> omega

def scan (body : Step k) (s : State k) : List Word → State k
  | [] => s
  | x :: xs => scan body (body.run x (s.tick 1)) xs

def forecast (body : Step k) (v : View k) : List Word → View k
  | [] => v
  | x :: xs => forecast body (body.preview x (v.tick 1)) xs

theorem scan_agrees (body : Step k) (xs : List Word) (s : State k) :
    (body.scan s xs).view = body.forecast s.view xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [scan, forecast, ih, body.agrees]; rfl

theorem scan_growth (body : Step k) (s : State k) (xs : List Word) :
    s.dst.data.size ≤ (body.scan s xs).dst.data.size ∧
    (body.scan s xs).dst.data.size ≤ s.dst.data.size + xs.length * body.emits := by
  induction xs generalizing s with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scan, List.length_cons, Nat.succ_mul]
    have h := body.growth x (s.tick 1)
    have := ih (body.run x (s.tick 1))
    simp only [State.tick] at *
    omega

theorem scan_safe (body : Step k) (s : State k) (xs : List Word) :
    (body.scan s xs).score ≤ s.score + xs.length * (2 + body.limit) := by
  induction xs generalizing s with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scan, List.length_cons, Nat.succ_mul]
    have := body.safe x (s.tick 1)
    have := s.tick_score 1
    exact Nat.le_trans (ih _) (by omega)

end Step

structure Script (k : Nat) where
  fixed : Nat
  rates : List Nat
  emits : List Nat
  markers : Nat
  run : List Buffer → State k → State k
  safe : ∀ inputs s, (run inputs s).score ≤ s.score + fixed + bill rates inputs
  growth : ∀ inputs s, s.dst.data.size ≤ (run inputs s).dst.data.size ∧
    (run inputs s).dst.data.size ≤ s.dst.data.size + (markers + bill emits inputs)
  preview : List Buffer → View k → View k
  agrees : ∀ inputs s, (run inputs s).view = preview inputs s.view

def Script.bound (p : Script k) : Cost :=
  .add (.lit p.fixed) (.mul (.lit (maxRate p.rates)) .param)

def Script.empty : Script k :=
  ⟨0, [], [], 0, fun _ s => s, fun _ _ => by simp [bill], fun _ _ => by simp [bill],
    fun _ v => v, fun _ _ => rfl⟩

/-- A step outside a scan has access only to the frame. Reuse the same
    emit proof with an ignored input word. -/
def Script.emit {cost : Nat} (read : Vector Word k → Timed Word cost) (rest : Script k) : Script k :=
  let step := Step.emit (fun digit => read digit.args)
  let unused : Word := ⟨0, by decide⟩
  { fixed := step.limit + rest.fixed
    rates := rest.rates
    emits := rest.emits
    markers := step.emits + rest.markers
    run inputs s := rest.run inputs (step.run unused s)
    preview inputs v := rest.preview inputs (step.preview unused v)
    agrees inputs s := by simp only [rest.agrees, step.agrees]
    safe inputs s := by
      have := step.safe unused s
      exact Nat.le_trans (rest.safe inputs (step.run unused s)) (by omega)
    growth inputs s := by
      have := step.growth unused s
      have := rest.growth inputs (step.run unused s)
      omega }

def Script.each (i : Nat) (body : Step k) (rest : Script k) : Script k where
  fixed := 2 + rest.fixed
  rates := charge (2 + body.limit) i rest.rates
  emits := charge body.emits i rest.emits
  markers := rest.markers
  run inputs s :=
    let src := inputs[i]?.getD Buffer.empty
    rest.run inputs (body.scan (s.tick 1) src.data.toList)
  preview inputs v :=
    let src := inputs[i]?.getD Buffer.empty
    rest.preview inputs (body.forecast (v.tick 1) src.data.toList)
  agrees inputs s := by
    dsimp only
    rw [rest.agrees, body.scan_agrees]
    rfl
  growth inputs s := by
    let xs := (inputs[i]?.getD Buffer.empty).data.toList
    have h := body.scan_growth (s.tick 1) xs
    have := rest.growth inputs (body.scan (s.tick 1) xs)
    rw [bill_charge]
    simp only [xs, State.tick, Array.length_toList] at *
    omega
  safe inputs s := by
    let xs := (inputs[i]?.getD Buffer.empty).data.toList
    have := body.scan_safe (s.tick 1) xs
    simp only [xs, Array.length_toList] at this
    have := s.tick_score 1
    rw [bill_charge]
    exact Nat.le_trans (rest.safe inputs (body.scan (s.tick 1) xs)) (by unfold xs; omega)

def probes (n m : Nat) := if n = 0 ∨ m = 0 then 0 else n + m - 1

def drainCost (base emits step test d cap n m : Nat) :=
  base + (if cap < d + emits * (n+m) then d else 0) +
    step * (n+m) + test * probes n m

/-- The same price is used by the length-only quote and the pool.
    With no word supplied, allow one new slot per input word. -/
def cappedCost (base : Nat) (visit : Cost) (d cap m : Nat) (limit : Option Word) : Nat :=
  match limit with
  | none => base + (if cap < d + m then d else 0) + visits visit true d m
  | some k => base + (if cap < d + min m (k.val - d) then d else 0) +
      cappedVisits visit d m k.val

private theorem cappedCost_le (base : Nat) (visit : Cost) (d cap m : Nat) (limit : Option Word) :
    cappedCost base visit d cap m limit ≤ cappedCost base visit d cap m none := by
  cases limit with
  | none => exact Nat.le_refl _
  | some k =>
    apply Nat.add_le_add _ (cappedVisits_le visit d m k.val)
    split <;> split <;> omega

/-- Price a final pass at the largest length allowed by the batch.
    Without an argument value the whole input may contribute. -/
def finalLength (d m rate : Nat) (index : Option Nat) (words : List Word) : Nat :=
  match index.bind (fun i => words[i]?) with
  | none => d + rate * m
  | some k => d + min (rate * m) (k.val - d)

theorem finalLength_nil (d m rate : Nat) (index : Option Nat) :
    finalLength d m rate index [] = d + rate * m := by
  cases index <;> simp [finalLength]

/-- Reservation formulas may inspect lengths, capacity and argument words.
    The public one-parameter bound remains an upper bound for all shapes. -/
inductive Plan where
  | uniform (bound : Cost)
  | scan (base : Nat) (rates : List Nat)
  | capped (base index : Nat) (visit : Cost)
  | batch (base : Nat) (growing : Bool) (visit : Cost)
  | finish (batch : Plan) (rate : Nat) (index : Option Nat) (price : Cost)
  | drain (base emits step test : Nat)
  | guardEq (index : Nat) (value : Word) (stop : Nat) (rest : Plan)
  | requireLength (width refusal : Nat) (rest : Plan)

/-- A missing argument requires coverage of both paths. On a known hit,
    do not evaluate even the reservation formula of the continuation. -/
def choice (arg : Option Word) (value : Word) (stop : Nat) (rest : Unit → Nat) : Nat :=
  match arg with
  | none => 1 + max stop (rest ())
  | some x => 1 + if x = value then stop else rest ()

def Plan.eval (plan : Plan) (b : Buffer) (inputs : List Buffer) (words : List Word := []) : Nat :=
  match plan with
  | .uniform bound => bound.eval (b.data.size + size inputs)
  | .scan base rates => base + bill rates inputs + b.potential
  | .capped base i visit =>
    cappedCost base visit b.data.size b.capacity (inputs.headD Buffer.empty).data.size words[i]?
  | .batch base growing visit =>
    let m := (inputs.headD Buffer.empty).data.size
    base + (if b.capacity < b.data.size + growing.toNat * m then b.data.size else 0) +
      visits visit growing b.data.size m
  | .finish prior rate index price =>
    let m := (inputs.headD Buffer.empty).data.size
    prior.eval b inputs words + price.eval (finalLength b.data.size m rate index words)
  | .drain base emits step test =>
    drainCost base emits step test b.data.size b.capacity
      (inputs.headD Buffer.empty).data.size (inputs.tail.headD Buffer.empty).data.size
  | .requireLength width refusal rest =>
    if b.data.size < width then refusal else rest.eval b inputs words
  | .guardEq i v stop rest => choice words[i]? v stop (fun _ => rest.eval b inputs words)

theorem Plan.eval_le (plan : Plan) (b : Buffer) (inputs : List Buffer) (words : List Word) :
    plan.eval b inputs words ≤ plan.eval b inputs := by
  induction plan with
  | capped base i visit =>
    simp only [eval, List.getElem?_nil]
    exact cappedCost_le ..
  | finish prior rate index price ih =>
    simp only [eval, finalLength_nil]
    apply Nat.add_le_add ih (Cost.eval_mono _ _)
    unfold finalLength
    split <;> omega
  | requireLength width refusal rest ih =>
    simp only [eval]
    split
    · exact Nat.le_refl _
    · exact ih
  | guardEq i v stop rest ih =>
    simp only [eval, List.getElem?_nil, choice]
    split
    · exact Nat.add_le_add_left (Nat.max_le.mpr ⟨Nat.le_max_left ..,
        Nat.le_trans ih (Nat.le_max_right ..)⟩) _
    · split
      · exact Nat.add_le_add_left (Nat.le_max_left ..) _
      · exact Nat.add_le_add_left (Nat.le_trans ih (Nat.le_max_right ..)) _
  | _ => exact Nat.le_refl _

def Plan.describe (plan : Plan) (f : ArrayFn) (suffix : String := "") : String :=
  let d := s!"len({f.array})"
  let cap := s!"cap({f.array})"
  match plan with
  | .uniform _ => ""
  | .requireLength width refusal rest =>
    let tail := (rest.describe f).dropPrefix " reserve "
    s!" reserve (if {d} < {width} then {refusal} else {tail})"
  | .guardEq i v stop rest =>
    let name := f.params[i]?.getD "?"
    let tail := (rest.describe f).dropPrefix " reserve "
    s!" reserve 1 + (if {name} = {v.val} then {stop} else {tail})"
  | .scan base rates =>
    let terms := (f.inputs.zip rates).filterMap fun (x, rate) =>
      if rate = 0 then none else some s!"{rate}*len({x})"
    let text := String.intercalate " + " ([toString base] ++ terms ++ [s!"max(0, 2*{d} - {cap})"])
    s!" reserve {text}"
  | .finish prior rate index price =>
    let m := s!"len({f.inputs.headD "input"})"
    let arg := if rate == 0 then d else match index with
      | none => s!"{d}+{m}"
      | some i => s!"{d}+min({m},max(0,{f.params[i]?.getD "?"}-{d}))"
    prior.describe f s!" + finish({arg})" ++ s!", finish(n) = {price.pretty}"
  | .capped base i visit =>
    let m := s!"len({f.inputs.headD "input"})"
    let k := f.params[i]?.getD "?"
    let counter := if k == "i" then "i'" else "i"
    let slack := s!"max(0,{k}-{d})"
    s!" reserve {base} + (if {d}+min({m},{slack}) > {cap} then {d} else 0) + sum({counter}=0..<{m}, visit({d}+min({counter},{slack}))){suffix} where visit(n) = {visit.pretty}"
  | .batch base growing visit =>
    let m := s!"len({f.inputs.headD "input"})"
    let arg := if growing then d ++ "+i" else d
    let copy := if growing then s!" + (if {d}+{m} > {cap} then {d} else 0)" else ""
    s!" reserve {base}{copy} + sum(i=0..<{m}, visit({arg})){suffix} where visit(n) = {visit.pretty}"
  | .drain base emits step test =>
    let n := s!"len({f.inputs.headD "left"})"
    let m := s!"len({f.inputs.tail.headD "right"})"
    let count := s!"({n}+{m})"
    let copy := if emits = 0 then "" else
      s!" + (if {d}+{emits}*{count} > {cap} then {d} else 0)"
    s!" reserve {base}{copy} + {step}*{count} + {test}*(if {n} = 0 or {m} = 0 then 0 else {count}-1)"

end V.Borrow.Stream

namespace V.Borrow

structure StreamOut (b : Buffer) (space budget added depth : Nat) (r : Bool) where
  result : Completion r
  after : Buffer
  work : Nat
  scratch : Nat
  paid : work ≤ budget
  fits : after.capacity + scratch ≤ b.capacity + space
  length : b.data.size ≤ after.data.size ∧ after.data.size ≤ b.data.size + added
  peak : Fin (depth + 1)
  unchanged : result.isFull = true → after = b ∧ scratch = 0

/-- Keep the length contract independent of the work plan. A padded
    public budget may hide the plan without weakening the growth bound. -/
def Stream.growth {n : Nat} (limit : Option (Fin n)) (args : Vector Word n) (d added : Nat) :=
  match limit with
  | none => added
  | some i => min added ((args.get i).val - d)

namespace Stream

/-- During a copy the old allocation is still live, so the entire new
    allocation must fit in free space. Reusing the destination costs none. -/
def required (b : Buffer) (added : Nat) : Nat :=
  if b.capacity < b.data.size + added then b.data.size + added else 0

/-- The single preflight decision and its effects on the actual result. -/
structure Admitted {b : Buffer} {space budget added depth : Nat} {r : Bool}
    (out : StreamOut b space budget added depth r) (refusal : Nat) : Prop where
  full : out.result.isFull = true ↔ space < required b added
  work : out.result.isFull = true → out.work ≤ refusal
  success : out.result.isFull = false →
    out.after.capacity = max b.capacity (b.data.size + added) ∧
    out.scratch = if b.capacity < b.data.size + added then b.capacity else 0

/-- A refusal bound independent of the input sizes, certified against
    the executable function even if its public work plan is padded. -/
structure Admission (decl : ArrayFn) (plan : Plan) (limit : Option (Fin decl.params.length))
    (markers : Nat) (emits : List Nat) (depth : Nat)
    (run : (b : Buffer) → (inputs : List Buffer) → (args : Vector Word decl.params.length) →
      (space : Nat) → StreamOut b space (plan.eval b inputs args.toList)
        (growth limit args b.data.size (markers + bill emits inputs)) depth decl.returnsWord) where
  refusal : Nat
  sound : ∀ b inputs args space, Admitted (run b inputs args space) refusal

/-- A report updates a fixed prefix in place. Shortness depends on the
    initialized length, even when there are spare slots. -/
structure CommitEffect {b : Buffer} {space budget added depth : Nat} {r : Bool}
    (out : StreamOut b space budget added depth r) (width : Nat) : Prop where
  short : out.result.isFull = true ↔ b.data.size < width
  work : out.result.isFull = true → out.work = 2
  capacity : out.after.capacity = b.capacity
  length : out.after.data.size = b.data.size
  scratch : out.scratch = 0
  suffix : out.after.data.toList.drop width = b.data.toList.drop width

/-- A witness about the executable stream. The check for a committing
    loan does not rely on the surface syntax or a particular work plan. -/
structure Commit (decl : ArrayFn) (plan : Plan) (limit : Option (Fin decl.params.length))
    (markers : Nat) (emits : List Nat) (depth : Nat)
    (run : (b : Buffer) → (inputs : List Buffer) → (args : Vector Word decl.params.length) →
      (space : Nat) → StreamOut b space (plan.eval b inputs args.toList)
        (growth limit args b.data.size (markers + bill emits inputs)) depth decl.returnsWord) where
  width : Nat
  positive : 0 < width
  sound : ∀ b inputs args space, CommitEffect (run b inputs args space) width

/-- A fixed edit has only a successful exit. This is a guarantee of
    the execution, independent of any bounds on appends or refusal cost. -/
structure Fixed (decl : ArrayFn) (plan : Plan) (limit : Option (Fin decl.params.length))
    (markers : Nat) (emits : List Nat) (depth : Nat)
    (run : (b : Buffer) → (inputs : List Buffer) → (args : Vector Word decl.params.length) →
      (space : Nat) → StreamOut b space (plan.eval b inputs args.toList)
        (growth limit args b.data.size (markers + bill emits inputs)) depth decl.returnsWord) : Type where
  direct : decl.contract = none
  sound : ∀ b inputs args space,
    let out := run b inputs args space
    out.result.isFull = false ∧ out.after.capacity = b.capacity ∧
      out.after.data.size = b.data.size ∧ out.scratch = 0

end Stream

structure StreamFn where
  decl : ArrayFn
  bound : Cost
  emits : List Nat
  markers : Nat
  depth : Nat := 0
  plan : Stream.Plan
  limit : Option (Fin decl.params.length) := none
  ceiling : ∀ b inputs, plan.eval b inputs ≤ bound.eval (b.data.size + Stream.size inputs)
  run : (b : Buffer) → (inputs : List Buffer) → (args : Vector Word decl.params.length) →
    (space : Nat) → StreamOut b space (plan.eval b inputs args.toList)
      (Stream.growth limit args b.data.size (markers + Stream.bill emits inputs)) depth decl.returnsWord
  admission : Option (Stream.Admission decl plan limit markers emits depth run) := none
  fixed : Option (Stream.Fixed decl plan limit markers emits depth run) := none
  refusal : Refusal := .full
  commit : Option (Stream.Commit decl plan limit markers emits depth run) := none

/-- The materialization pass starts from the original frame. A leading
    guard may have already paid to initialize the planning pass. -/
def StreamFn.make (decl : ArrayFn) (planInit prepared : Nat)
    (init : Vector Word decl.params.length → Timed (Vector Word k) planInit)
    (replay : Vector Word decl.params.length → Timed Unit prepared)
    (body : Stream.Script k) (ret : Exit (Vector Word k) decl.returnsWord) :
    Except String StreamFn := do
  -- One initial potential allowance suffices for the entire sequence of
  -- reallocations. The capacity test costs one, refusal another.
  let writeInit := prepared + planInit
  let estimate := Cost.add body.bound (.lit (planInit + writeInit + 1 + max 1 ret.cost))
  let bound := decl.budget.getD estimate.normalize
  let some proof := estimate.proveBound bound | throw (estimate.boundFailure bound)
  let base := body.fixed + (planInit + writeInit + 1 + max 1 ret.cost)
  let shape := Stream.Plan.scan base body.rates
  let plan := if decl.budget.isSome then Stream.Plan.uniform bound else shape
  have covers (b : Buffer) (inputs : List Buffer) :
      shape.eval b inputs ≤ bound.eval (b.data.size + Stream.size inputs) := by
    have cost := proof.sound (b.data.size + Stream.size inputs)
    have := Stream.bill_le body.rates inputs b.data.size
    have allowance : b.potential ≤ b.data.size := by
      have := b.fits
      unfold Buffer.potential
      omega
    simp only [estimate, Stream.Script.bound, Cost.eval] at cost
    simp only [shape, Stream.Plan.eval, base]
    omega
  return {
    decl, bound, limit := none, emits := body.emits, markers := body.markers, plan
    ceiling b inputs := by
      unfold plan
      split
      · exact Nat.le_refl _
      · exact covers b inputs
    run b inputs args space :=
      let frame := init args
      let start : Stream.State k := ⟨frame.val, b, b.capacity, frame.spent, frame.spent⟩
      let forecast := body.preview inputs start.view
      let peak := max forecast.peak forecast.cap
      let materialize := fun (_ : Unit) => body.run inputs start
      have same : (materialize ()).view = forecast := body.agrees inputs start
      have safe := body.safe inputs start
      have credit : shape.eval b inputs ≤ plan.eval b inputs args.toList := by
        unfold plan
        split
        · exact covers b inputs
        · exact Nat.le_refl _
      have credit : body.fixed + (planInit + writeInit + 1 + max 1 ret.cost) + Stream.bill body.rates inputs + b.potential ≤ plan.eval b inputs args.toList := credit
      have score : forecast.plan + (materialize ()).write + (materialize ()).dst.potential ≤
          frame.spent + frame.spent + b.potential + body.fixed + Stream.bill body.rates inputs := by
        rw [← same]
        exact safe
      have initPaid := frame.paid
      if fits : peak ≤ b.capacity + space then
        let s := materialize ()
        let result := ret.run s.vars
        have cap : s.dst.capacity = forecast.cap := congrArg Stream.View.cap same
        let prior := replay args
        ⟨.ok result.val, s.dst, forecast.plan + 1 + prior.spent + s.write + result.spent,
          peak - s.dst.capacity, by
            have := result.paid
            have priorPaid := prior.paid
            unfold s writeInit at *
            omega,
          by rw [cap]; unfold peak at *; omega, body.growth inputs start, 0, by simp [Completion.isFull]⟩
      else
        ⟨.full, b, forecast.plan + 2, 0, by unfold writeInit at *; omega, by omega, by simp, 0, by simp⟩
  }

def StreamFn.summary (f : StreamFn) : String :=
  let params := ("mut array " ++ f.decl.array) :: (f.decl.inputs.map ("array " ++ ·) ++
    f.decl.params.map ("word " ++ ·))
  let ret := if f.decl.returnsWord then " returns word" else ""
  let sizeName := if f.decl.params.contains "n" then "n(arrays)" else "n"
  let signature := s!"{f.decl.name}({String.intercalate ", " params}){ret} steps at_most {f.bound.prettyAt sizeName} frames {1+f.depth} {sizeName}=sum of lengths"
  let terms := (f.decl.inputs.zip f.emits).filterMap fun (name, count) =>
    match count with
    | 0 => none
    | 1 => some s!"len({name})"
    | n => some s!"{n}*len({name})"
  let terms := if f.markers == 0 then terms else toString f.markers :: terms
  let growth := if terms.isEmpty then "0" else String.intercalate " + " terms
  let growth := match f.limit with
    | none => growth
    | some i => s!"min({growth}, max(0, {f.decl.params[i.val]} - len({f.decl.array})))"
  -- A final commit in the source can be bypassed by an early return.
  -- Only the same certificate used by owning calls justifies a definite report.
  let commit := match f.commit, f.decl.body.getLast? with
    | some cert, _ => s!" commit first {cert.width} of {f.decl.array} on short unchanged"
    | none, some (.commit dest fields) =>
      s!" may skip commit of first {fields.length} of {dest} on early return"
    | _, _ => ""
  let refusal := match f.decl.contract, f.admission with
    | some _, some cert => s!" preallocate once on full unchanged steps at_most {cert.refusal}"
    | _, _ => ""
  if f.fixed.isSome then s!"{signature} length unchanged capacity unchanged readers unchanged scratch 0"
  else s!"{signature} append at_most {growth}{commit}{f.plan.describe f.decl}{refusal}"

end V.Borrow
