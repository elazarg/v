import V2.Replace
import V2.Scope
import V2.Stream.Sound
import V2.Loan

/-!
# Lexical loans

Removing the target from the context before resolving readers prevents
a mutable loan from also appearing as a reader. A successful stream
receives a real pending owner. Its write consumes that owner's credit.
-/
namespace V2.Named
open Static Store

private theorem max_le (rs : List (List Word)) (n x : Nat)
    (start : x ≤ n) (bound : ∀ ys ∈ rs, ys.length ≤ n) :
    rs.foldl (fun a b => max a b.length) x ≤ n := by
  induction rs generalizing x with
  | nil => exact start
  | cons b rs ih =>
    exact ih _ (Nat.max_le.mpr ⟨start, bound b (by simp)⟩)
      (fun ys h => bound ys (by simp [h]))

/-- A call may mention the entry spare capacity of its target. Snapshot it as
a lexical word because reserving between stream passes can change capacity.
Length remains constant until commit. Neither view duplicates the owner. -/
def pickLoan (key : String) (xs : Fields) : Except String (Pick xs .buffer) := do
  let p ← pick key .buffer xs
  let snapshot := pureEdit (a := .buffer) (b := .pair .buffer .word)
    (fun b => (b, BitVec.ofNat 32 b.spare))
    (by intro b; simp [Kind.measure, Account.totals, pair, wordSize])
  return ⟨(s!"{key}.spare",.word) :: p.rest,
    .seq p.take (.seq (.first snapshot) .assoc),
    .seq (.second (eraseWord (layout p.rest))) p.put⟩

/-- Arguments are evaluated inside the following edit, once per pass.
Collect their fixed charge up front, so the evaluator can reject an
unaffordable argument without entering the helper. -/
private def prepay (k : Kind) (args : Scalar.Args) : Code k k :=
  liftEdit (a := k) (b := k) {
    apply := id
    same := fun _ => rfl
    price := fun _ => args.cost
    mono := fun _ => Nat.le_refl _
    actual := fun _ => args.cost
    paid := fun _ => Nat.le_refl _
    formula := .lit args.cost
    agrees := fun _ => rfl
    preflight := some fun _ left => decide (args.cost ≤ left)
  }

def arguments (xs : Fields) (key : String) (args : Scalar.Args) (b : Buffer) (v : Value xs) :=
  (args.run (Scalar.put (env xs v) s!"len({key})" (BitVec.ofNat 32 b.data.length))).1

def editBuffer (f : Loan.Func) (b : Buffer) (rs : List (List Word)) (args : List Word) :
    Word × Buffer :=
  let out := f.run b.data rs args
  (out.2, ⟨out.1, b.cap, (f.length ..).symm ▸ b.fits⟩)


def loan (f : Loan.Func) (xs : Fields) (key : String) (rs : List (Reader xs)) (args : Scalar.Args) :
    Code (.pair .buffer (layout xs)) (.pair .word (.pair .buffer (layout xs))) :=
  .seq (prepay (.pair .buffer (layout xs)) args) (.call (liftEdit (a := .pair .buffer (layout xs))
    (b := .pair .word (.pair .buffer (layout xs))) {
      apply := fun (b,v) =>
        let r := editBuffer f b (inputs rs v) (arguments xs key args b v)
        (r.1,r.2,v)
      same := by
        rintro ⟨b,v⟩
        simp [Kind.measure, Account.totals, pair, wordSize, editBuffer, bufferSize, Buffer.stock,
          Buffer.cells, Stock.ofSize, f.length]
      formula := f.body.bound
      agrees := fun _ => rfl
      price := f.cost
      mono := f.mono
      actual := fun (b,v) =>
        (f.execute b.data (inputs rs v) (arguments xs key args b v)).2.steps.peak
      paid := by
        rintro ⟨b,v⟩
        refine Nat.le_trans (f.sound b.data (inputs rs v) (arguments xs key args b v)).1.1
          (f.mono ?_)
        exact max_le _ _ _ (Nat.le_add_right _ _) (fun bs h =>
          Nat.le_trans (inputs_bound rs v bs h) (Nat.le_add_left _ _))
    }))

abbrev Packet (xs : Fields) := Kind.pair .buffer (layout xs)
abbrev Ticket (xs : Fields) := Kind.pair .pending (layout xs)
abbrev Sized (xs : Fields) := Kind.pair (.pair .buffer .word) (layout xs)

/-- A plan over the explicit output limit takes the failure arm without
making any edits. In range the conversion to 32 bits is exact. -/
def plan (f : Stream.Func) (xs : Fields) (key : String) (rs : List (Reader xs))
    (args : Scalar.Args) (limit : Nat) : Code (Packet xs) (.sum (Sized xs) (Packet xs)) :=
  .seq (prepay (Packet xs) args) (liftEdit (a := Packet xs) (b := .sum (Sized xs) (Packet xs)) {
    apply := fun (b,v) =>
      let n := (f.run (inputs rs v) (arguments xs key args b v)).1.length
      if n ≤ limit ∧ n < 2^32 then .inl ((b,BitVec.ofNat 32 n),v) else .inr (b,v)
    same := by
      rintro ⟨b,v⟩
      by_cases h : (f.run (inputs rs v) (arguments xs key args b v)).1.length ≤ limit ∧
          (f.run (inputs rs v) (arguments xs key args b v)).1.length < 2^32
      all_goals simp [h, Packet, Sized, Kind.measure, Account.totals, pair, wordSize, sum] <;> exact ⟨rfl,rfl,rfl,rfl⟩
    formula := Modules.Replacement.translate (f.body.bound true)
    agrees := Modules.Replacement.translate_eval _
    price := f.cost
    mono := f.mono
    actual := fun (b,v) =>
      (f.pass (inputs rs v) (arguments xs key args b v)).2.steps.peak
    paid := by
      rintro ⟨b,v⟩
      exact (f.work_bounded _ _ _ (fun bs h => Nat.le_trans (inputs_bound rs v bs h)
        (Nat.le_add_left _ _))).1.1
  })

def commit (f : Stream.Func) (xs : Fields) (key : String) (rs : List (Reader xs))
    (args : Scalar.Args) : Code (Ticket xs) (.pair .word (Packet xs)) :=
  .seq (prepay (Ticket xs) args) (.seq (liftEdit (a := Ticket xs)
    (b := .pair .word (.pair (.pair .pending .writer) (layout xs))) {
    apply := fun (p,v) =>
      let r := f.run (inputs rs v) (arguments xs key args p.buf v)
      let a := r.1.toArray
      (r.2, (p,fun i => a[i]?.getD 0), v)
    same := by
      rintro ⟨p,v⟩
      simp [Ticket, Kind.measure, Account.totals, pair, free, wordSize]
    formula := Modules.Replacement.translate (f.body.bound true)
    agrees := Modules.Replacement.translate_eval _
    price := f.cost
    mono := f.mono
    actual := fun (p,v) =>
      (f.pass (inputs rs v) (arguments xs key args p.buf v)).2.steps.peak
    paid := by
      rintro ⟨p,v⟩
      exact (f.work_bounded _ _ _ (fun bs h => Nat.le_trans (inputs_bound rs v bs h)
        (Nat.le_add_left _ _))).1.1
  }) (.second (.first (.prim .write))))

def stream (f : Stream.Func) (xs : Fields) (key : String) (rs : List (Reader xs))
    (args : Scalar.Args) (limit : Nat) :
    Code (Packet xs) (.sum (.pair .word (Packet xs)) (Packet xs)) :=
  .call (.seq (plan f xs key rs args limit)
    (.branch (.seq (.first (.prim (.request limit))) (.seq .dist
      (.branch (.seq (commit f xs key rs args) .inl) .inr))) .inr))

end V2.Named
