import V2.Resume
import V2.Imports

/-!
# Dispatch from an owner's public continuation contract

The holder chooses the additional words after obtaining a quote. Packing
them into the implementation's input preserves all resource measures of
the owner. Admission runs the same program as a named procedure call.
-/
namespace V2.Named.Next
open Static Store

variable {owner : Kind}

/-- The arity of the word arguments is part of the handle's signature. -/
abbrev Words (c : Next owner) := Vector Word c.signature.params.tail.length

private def packWords {n : Nat} (ws : Vector Word n) : (xs : Fields) →
    xs.all (fun field => decide (field.2 = Kind.word)) = true →
    (pos : Nat) → pos + xs.length = n →
    {v : Value xs // (layout xs).measure.totals v = (0, 0, 0, 0)}
  | [], _, _, _ => ⟨(), rfl⟩
  | (_, k) :: xs, ok, pos, count => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨rfl, tail⟩ := ok
    simp only [List.length_cons] at count
    let more := packWords ws xs tail (pos + 1) (by omega)
    refine ⟨(ws.get ⟨pos, by omega⟩, more.val), ?_⟩
    simpa only [layout, Kind.measure, pair, wordSize, Account.totals, Nat.zero_add]
      using more.property

private def pack (b : Signature) (ok : b.takes owner = true) (h : owner.denote)
    (ws : Vector Word b.params.tail.length) :
    {v : b.Input // (layout b.params).measure.totals v = owner.measure.totals h} := by
  rcases b with ⟨key, xs, ys, bill, cs⟩
  cases xs with
  | nil => simp [Signature.takes] at ok
  | cons field xs =>
    rcases field with ⟨name, k⟩
    simp only [Signature.takes, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨eq, tail⟩ := ok
    subst k
    let more := packWords ws xs tail 0 (Nat.zero_add xs.length)
    refine ⟨(h, more.val), ?_⟩
    have free := more.property
    simp only [Account.totals, Prod.mk.injEq] at free
    simp only [layout, Kind.measure, pair, Account.totals, free.1, free.2.1, free.2.2.1,
      free.2.2.2, Nat.add_zero]

def input (c : Next owner) (h : owner.denote) (ws : c.Words) : c.signature.Input :=
  (pack c.signature c.takes h ws).val

theorem input_totals (c : Next owner) (h : owner.denote) (ws : c.Words) :
    (layout c.signature.params).measure.totals (c.input h ws) = owner.measure.totals h :=
  (pack c.signature c.takes h ws).property

def run (c : Next owner) (f : c.signature.Implementation) (h : owner.denote)
    (ws : c.Words) (s : Nat) : c.signature.Output × Usage :=
  f.code.run sem (c.input h ws) s

def dispatch (c : Next owner) (f : c.signature.Implementation) (h : owner.denote)
    (ws : c.Words) (b : Budget) : Option (c.signature.Output × Usage) :=
  f.code.admit sem (c.input h ws) b

def Within (quote available : Budget) : Prop :=
  quote.steps ≤ available.steps ∧ quote.cells ≤ available.cells ∧ quote.frames ≤ available.frames

theorem Within.refl (b : Budget) : Within b b :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

/-- The full contract refers to the packed input, including the actual word
values. The resource consequences need only the holder's own measures. -/
structure Receipt (c : Next owner) (h : owner.denote) (ws : c.Words) (s : Nat)
    (r : c.signature.Output × Usage) : Prop where
  contract : c.signature.contract.ensures (c.input h ws) s r
  fits : r.2.Fits (c.budget h)
  growth : (layout c.signature.results).measure.size r.1 ≤
    owner.measure.size h + c.signature.bill.growth
  balanced : Balanced owner.measure (layout c.signature.results).measure h r

theorem run_receipt (c : Next owner) (f : c.signature.Implementation) (h : owner.denote)
    (ws : c.Words) (s : Nat) : c.Receipt h ws s (c.run f h ws s) := by
  have totals := c.input_totals h ws
  simp only [Account.totals, Prod.mk.injEq] at totals
  have terms := f.implements (c.input h ws) s trivial
  have price := f.billed (owner.measure.size h) (c.input h ws) s (Nat.le_of_eq totals.1)
  refine ⟨terms, price.1, ?_, ?_⟩
  · simpa only [totals.1, run] using price.2
  · simpa only [Balanced, totals.2.1, totals.2.2.1, run] using terms.2.2.1

/-- At this quote or above it, admission reaches the exact result selected
by the implementation at the supplied free-cell count. -/
theorem dispatch_sound (c : Next owner) (f : c.signature.Implementation) (h : owner.denote)
    (ws : c.Words) (b : Budget) (paid : Within (c.budget h) b) :
    let r := c.run f h ws b.cells
    c.dispatch f h ws b = some r ∧ c.Receipt h ws b.cells r := by
  have receipt := c.run_receipt f h ws b.cells
  obtain ⟨steps, cells, frames⟩ := receipt.fits
  refine ⟨(Prog.admit_iff Store.valid _ _ _ _).mpr ⟨rfl, ?_⟩, receipt⟩
  exact ⟨Nat.le_trans steps paid.1, Nat.le_trans cells paid.2.1, Nat.le_trans frames paid.2.2⟩

/-- A positive source test funds dispatch on the inspected handle for
every choice of supplied words and every implementation of its interface.
The caller pays separately for the test and argument expressions. -/
theorem test_admits (c : Next owner) (f : c.signature.Implementation) (h : owner.denote)
    (ws : c.Words) (b : Budget) (space : Nat)
    (yes : ((c.test b).code.run sem h space).1 = .inl h) :
    let r := c.run f h ws b.cells
    c.dispatch f h ws b = some r ∧ c.Receipt h ws b.cells r := by
  apply c.dispatch_sound
  rw [c.test_run] at yes
  split at yes
  · assumption
  · contradiction

/-- At the procedure boundary produced by Pool.applyProc, dispatch is
exactly the linked call on the packed handle and arguments. This also
covers an unchanged local body whose own imports are rebound. -/
theorem invoke_eq_dispatch (p : Procedure) (ok : p.signature.takes owner = true)
    (env : Providers) (h : owner.denote) (ws : (p.next ok).Words) (b : Budget) :
    (p.invoke.link env).admit sem ((p.next ok).input h ws) b =
      (p.next ok).dispatch (p.binding env) h ws b := rfl

theorem test_invoke (p : Procedure) (ok : p.signature.takes owner = true)
    (env : Providers) (h : owner.denote) (ws : (p.next ok).Words) (b : Budget) (space : Nat)
    (yes : (((p.next ok).test b).code.run sem h space).1 = .inl h) :
    let c := p.next ok
    let r := (p.invoke.link env).run sem (c.input h ws) b.cells
    (p.invoke.link env).admit sem (c.input h ws) b = some r ∧ c.Receipt h ws b.cells r :=
  (p.next ok).test_admits (p.binding env) h ws b space yes

theorem dispatch_quote (c : Next owner) (f : c.signature.Implementation) (h : owner.denote)
    (ws : c.Words) :
    let b := c.budget h
    let r := c.run f h ws b.cells
    c.dispatch f h ws b = some r ∧ c.Receipt h ws b.cells r :=
  c.dispatch_sound f h ws _ (.refl _)

theorem dispatch_receipt {c : Next owner} {f : c.signature.Implementation} {h : owner.denote}
    {ws : c.Words} {b : Budget} {r : c.signature.Output × Usage}
    (admitted : c.dispatch f h ws b = some r) : c.Receipt h ws b.cells r := by
  obtain ⟨rfl, _⟩ := (Prog.admit_iff Store.valid _ _ _ _).mp admitted
  exact c.run_receipt f h ws b.cells

/-- A public result yields a successor owner along a path through its
products and the selected arms of its sums. A sealed owner may be
returned whole. No path descends into its private representation. -/
inductive Yield (k : Kind) (handle : k.denote) : (result : Kind) → result.denote → Prop where
  | self : Yield k handle k handle
  | fst {a b : Kind} {x : a.denote} {y : b.denote} :
    Yield k handle a x → Yield k handle (.pair a b) (x, y)
  | snd {a b : Kind} {x : a.denote} {y : b.denote} :
    Yield k handle b y → Yield k handle (.pair a b) (x, y)
  | inl {a b : Kind} {x : a.denote} :
    Yield k handle a x → Yield k handle (.sum a b) (Sum.inl x)
  | inr {a b : Kind} {y : b.denote} :
    Yield k handle b y → Yield k handle (.sum a b) (Sum.inr y)

theorem Yield.size_le {k result : Kind} {handle : k.denote} {value : result.denote}
    (path : Yield k handle result value) :
    k.measure.size handle ≤ result.measure.size value := by
  induction path with
  | self => exact Nat.le_refl _
  | fst _ ih => exact Nat.le_trans ih (Nat.le_add_right ..)
  | snd _ ih => exact Nat.le_trans ih (Nat.le_add_left ..)
  | inl _ ih | inr _ ih => exact ih

section
variable {c : Next owner} {h : owner.denote} {ws : c.Words} {s : Nat}
  {r : c.signature.Output × Usage}

/-- Quote the next call at the successor's actual size. The previous
growth allowance gives a conservative quote available before either call. -/
theorem Receipt.yield_bound_of (receipt : c.Receipt h ws s r)
    {k : Kind} {handle : k.denote} (path : Yield k handle (layout c.signature.results) r.1)
    (next : Next k) :
    Within (next.budget handle)
      (next.signature.bill.budget (owner.measure.size h + c.signature.bill.growth)) := by
  have le := Nat.le_trans path.size_le receipt.growth
  exact ⟨Nat.add_le_add le (next.signature.bill.offer.steps.mono (Nat.add_le_add_right le _)),
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) _, Nat.le_refl _⟩

/-- A fresh allowance computed before the first call funds the continuation.
The successor may use a different kind, provider and number of arguments. -/
theorem Receipt.resume_of (receipt : c.Receipt h ws s r)
    {k : Kind} {handle : k.denote} (path : Yield k handle (layout c.signature.results) r.1)
    (next : Next k) (f : next.signature.Implementation) (args : next.Words) :
    let b := next.signature.bill.budget (owner.measure.size h + c.signature.bill.growth)
    let out := next.run f handle args b.cells
    next.dispatch f handle args b = some out ∧ next.Receipt handle args b.cells out :=
  next.dispatch_sound f _ args _ (receipt.yield_bound_of path next)

private def unpack {k : Kind} {name : String} {xs : Fields} (one : xs = [(name, k)]) (v : Value xs) :
    {a : k.denote // Yield k a (layout xs) v} := by
  subst xs
  exact ⟨v.1, .fst .self⟩

/-- Recover the owner from a single-result yield. -/
def yielded (c : Next owner) {k : Kind} {name : String}
    (one : c.signature.results = [(name, k)]) (v : c.signature.Output) : k.denote :=
  (unpack one v).val

theorem Receipt.yield_bound (receipt : c.Receipt h ws s r)
    {k : Kind} {name : String} (one : c.signature.results = [(name, k)]) (next : Next k) :
    Within (next.budget (c.yielded one r.1))
      (next.signature.bill.budget (owner.measure.size h + c.signature.bill.growth)) :=
  receipt.yield_bound_of (unpack one r.1).property next

theorem Receipt.resume (receipt : c.Receipt h ws s r)
    {k : Kind} {name : String} (one : c.signature.results = [(name, k)]) (next : Next k)
    (f : next.signature.Implementation) (args : next.Words) :
    let successor := c.yielded one r.1
    let b := next.signature.bill.budget (owner.measure.size h + c.signature.bill.growth)
    let out := next.run f successor args b.cells
    next.dispatch f successor args b = some out ∧ next.Receipt successor args b.cells out :=
  receipt.resume_of (unpack one r.1).property next f args

end
end V2.Named.Next
