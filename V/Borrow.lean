import V.Replace
import V.Scope
import V.Stream.Sound
import V.Loan
import V.Loan.Meter
import V.Stream.Meter

/-!
# Lexical loans

Removing the target from the context before resolving readers prevents
a mutable loan from also appearing as a reader. A successful stream
receives a real pending owner. Its write consumes that owner's credit.
-/
namespace V.Named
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
  let snapshot := observedEdit (a := .buffer) (b := .pair .buffer .word)
    (fun b => (b, BitVec.ofNat 32 b.spare))
    (by intro b; simp [Kind.measure, Account.totals, pair, wordSize])
    (fun m => [.pair m .unknown])
    (fun _ _ _ ok => ⟨_, List.mem_singleton_self _, ok, trivial⟩)
  return ⟨(s!"{key}.spare",.word) :: p.rest,
    .seq p.take (.seq (.first snapshot) .assoc),
    .seq (.second (eraseWord (layout p.rest))) p.put⟩

private def arity : Scalar.Args → Nat
  | .nil => 0
  | .cons _ rest => arity rest + 1

private theorem arity_run (args : Scalar.Args) (vars : Scalar.Env) :
    (args.run vars).1.length = arity args := by
  cases args with
  | nil => rfl
  | cons _ rest => simp [Scalar.Args.run, arity, arity_run rest vars]

/-- The prepaid edit computes a read-only table of argument values once.
Later path checks receive the table, never the costly expressions. -/
private def stage (args : Scalar.Args) (vars : Scalar.Env) : Nat → Word :=
  let values := ((args.runWithin vars args.cost).getD ([],0)).1.toArray
  fun i => values[i]?.getD 0

private def unpack (args : Scalar.Args) (values : Nat → Word) : List Word :=
  (List.range (arity args)).map values

private theorem unpack_stage (args : Scalar.Args) (vars : Scalar.Env) :
    unpack args (stage args vars) = (args.run vars).1 := by
  simp only [unpack,stage,Scalar.Args.runWithin_spec,Scalar.limit,args.paid vars,ite_true,
    Option.getD_some]
  apply List.ext_getElem (by simp [arity_run])
  intro i _ hi
  simp [List.getElem?_eq_getElem hi]

private def prepay (k : Kind) (args : Scalar.Args) (vars : k.denote → Scalar.Env) :
    Code k (.pair k .writer) :=
  liftEdit (a := k) (b := .pair k .writer) {
    apply := fun x => (x,stage args (vars x))
    same := fun _ => rfl
    price := fun _ => args.cost
    mono := fun _ => Nat.le_refl _
    actual := fun _ => args.cost
    paid := fun _ => Nat.le_refl _
    formula := .lit args.cost
    agrees := fun _ => rfl
    flow := fun m => [.pair m .unknown]
    describes := fun _ _ _ ok => ⟨_, List.mem_singleton_self _, ok, trivial⟩
    preflight := some fun _ left => decide (args.cost ≤ left)
    preflight_ok := by
      intro test yes x n
      cases yes
      simp
  }

def arguments (xs : Fields) (key : String) (args : Scalar.Args) (b : Buffer) (v : Value xs) :=
  unpack args (stage args (Scalar.put (env xs v) s!"len({key})" (BitVec.ofNat 32 b.data.length)))

theorem arguments_eq (xs : Fields) (key : String) (args : Scalar.Args) (b : Buffer) (v : Value xs) :
    arguments xs key args b v =
      (args.run (Scalar.put (env xs v) s!"len({key})" (BitVec.ofNat 32 b.data.length))).1 :=
  unpack_stage _ _

def editBuffer (f : Loan.Func) (b : Buffer) (rs : List (List Word)) (args : List Word) :
    Word × Buffer :=
  let out := f.run b.data rs args
  (out.2, ⟨out.1, b.cap, (f.length ..).symm ▸ b.fits⟩)


def loan (f : Loan.Func) (xs : Fields) (key : String) (rs : List (Reader xs)) (args : Scalar.Args) :
    Code (.pair .buffer (layout xs)) (.pair .word (.pair .buffer (layout xs))) :=
  .seq (prepay (.pair .buffer (layout xs)) args (fun (b,v) =>
      Scalar.put (env xs v) s!"len({key})" (BitVec.ofNat 32 b.data.length)))
    (.call (liftEdit (a := .pair (.pair .buffer (layout xs)) .writer)
    (b := .pair .word (.pair .buffer (layout xs))) {
      apply := fun ((b,v),table) =>
        let r := editBuffer f b (inputs rs v) (unpack args table)
        (r.1,r.2,v)
      same := by
        rintro ⟨⟨b,v⟩,table⟩
        simp [Kind.measure, Account.totals, pair, free, wordSize, editBuffer, bufferSize, Buffer.stock,
          Buffer.cells, Stock.ofSize, f.length]
      flow := fun m => [.pair .unknown m.fst]
      describes := by
        rintro ⟨⟨b,v⟩,table⟩ root m h
        refine ⟨_, List.mem_singleton_self _, trivial, ?_⟩
        have prev := Fact.Holds.fst h
        simpa only [Kind.measure, pair, bufferSize, editBuffer, Buffer.spare, f.length]
          using prev
      formula := f.body.bound
      agrees := fun _ => rfl
      price := f.cost
      mono := f.mono
      actual := fun ((b,v),table) =>
        (f.execute b.data (inputs rs v) (unpack args table)).2.steps.peak
      preflight := some fun ((b,v),table) fuel =>
        f.fitsSteps b.data (inputs rs v) (unpack args table) fuel
      preflight_ok := by
        rintro test yes ⟨⟨b,v⟩,table⟩ fuel
        cases yes
        exact f.fitsSteps_iff _ _ _ _
      paid := by
        rintro ⟨⟨b,v⟩,table⟩
        refine Nat.le_trans (f.sound b.data (inputs rs v) (unpack args table)).1.1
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
  .seq (prepay (Packet xs) args (fun (b,v) =>
      Scalar.put (env xs v) s!"len({key})" (BitVec.ofNat 32 b.data.length)))
    (liftEdit (a := .pair (Packet xs) .writer) (b := .sum (Sized xs) (Packet xs)) {
    apply := fun ((b,v),table) =>
      let n := (f.run (inputs rs v) (unpack args table)).1.length
      if n ≤ limit ∧ n < 2^32 then .inl ((b,BitVec.ofNat 32 n),v) else .inr (b,v)
    same := by
      rintro ⟨⟨b,v⟩,table⟩
      by_cases h : (f.run (inputs rs v) (unpack args table)).1.length ≤ limit ∧
          (f.run (inputs rs v) (unpack args table)).1.length < 2^32
      all_goals simp [h, Packet, Sized, Kind.measure, Account.totals, pair, free, wordSize, sum] <;> exact ⟨rfl,rfl,rfl,rfl⟩
    flow := fun m => [.inl (.pair (.pair m.fst.fst .unknown) m.fst.snd), .inr m.fst]
    describes := by
      rintro ⟨⟨b,v⟩,table⟩ root m h
      dsimp only
      by_cases fits : (f.run (inputs rs v) (unpack args table)).1.length ≤ limit ∧
          (f.run (inputs rs v) (unpack args table)).1.length < 2^32
      · erw [ite_eq_left fits]
        exact ⟨_, List.mem_cons_self, ⟨h.fst.fst, trivial⟩, h.fst.snd⟩
      · erw [ite_eq_right fits]
        exact ⟨.inr m.fst, by simp, h.fst⟩
    formula := Modules.Replacement.translate (f.body.bound true)
    agrees := Modules.Replacement.translate_eval _
    price := f.cost
    mono := f.mono
    actual := fun ((b,v),table) =>
      (f.pass (inputs rs v) (unpack args table)).2.steps.peak
    preflight := some fun ((_,v),table) fuel =>
      f.fitsSteps (inputs rs v) (unpack args table) fuel
    preflight_ok := by
      rintro test yes ⟨⟨_,v⟩,table⟩ fuel
      cases yes
      exact f.fitsSteps_iff _ _ _
    paid := by
      rintro ⟨⟨b,v⟩,table⟩
      exact (f.work_bounded _ _ _ (fun bs h => Nat.le_trans (inputs_bound rs v bs h)
        (Nat.le_add_left _ _))).1.1
  })

def commit (f : Stream.Func) (xs : Fields) (key : String) (rs : List (Reader xs))
    (args : Scalar.Args) : Code (Ticket xs) (.pair .word (Packet xs)) :=
  .seq (prepay (Ticket xs) args (fun (p,v) =>
      Scalar.put (env xs v) s!"len({key})" (BitVec.ofNat 32 p.buf.data.length)))
    (.seq (liftEdit (a := .pair (Ticket xs) .writer)
    (b := .pair .word (.pair (.pair .pending .writer) (layout xs))) {
    apply := fun ((p,v),table) =>
      let r := f.run (inputs rs v) (unpack args table)
      let a := r.1.toArray
      (r.2, (p,fun i => a[i]?.getD 0), v)
    same := by
      rintro ⟨⟨p,v⟩,table⟩
      simp [Ticket, Kind.measure, Account.totals, pair, free, wordSize]
    flow := fun m => [.pair .unknown (.pair (.pair m.fst.fst .unknown) m.fst.snd)]
    describes := by
      rintro ⟨⟨p,v⟩,table⟩ root m h
      exact ⟨_, List.mem_singleton_self _, trivial, ⟨h.fst.fst, trivial⟩, h.fst.snd⟩
    formula := Modules.Replacement.translate (f.body.bound true)
    agrees := Modules.Replacement.translate_eval _
    price := f.cost
    mono := f.mono
    actual := fun ((p,v),table) =>
      (f.pass (inputs rs v) (unpack args table)).2.steps.peak
    preflight := some fun ((_,v),table) fuel =>
      f.fitsSteps (inputs rs v) (unpack args table) fuel
    preflight_ok := by
      rintro test yes ⟨⟨_,v⟩,table⟩ fuel
      cases yes
      exact f.fitsSteps_iff _ _ _
    paid := by
      rintro ⟨⟨p,v⟩,table⟩
      exact (f.work_bounded _ _ _ (fun bs h => Nat.le_trans (inputs_bound rs v bs h)
        (Nat.le_add_left _ _))).1.1
  }) (.second (.first (.prim .write))))

def stream (f : Stream.Func) (xs : Fields) (key : String) (rs : List (Reader xs))
    (args : Scalar.Args) (limit : Nat) :
    Code (Packet xs) (.sum (.pair .word (Packet xs)) (Packet xs)) :=
  .call (.seq (plan f xs key rs args limit)
    (.branch (.seq (.first (.prim (.request limit))) (.seq .dist
      (.branch (.seq (commit f xs key rs args) .inl) .inr))) .inr))

end V.Named
