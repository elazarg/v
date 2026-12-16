import V2.AmortizedCheck

/-!
# Combining direct and amortized estimates locally

A direct price bounds the actual demand. An amortized price can also spend input potential, and accounts for
potential retained on output. A local comparison first restores a bound on
the input potential. Only then can we combine the smaller direct bounds.

We advance the logical size ceiling in program order. An edit is priced at
the size reaching it, independently of allocations in its continuation.
-/
namespace V2

def Demand.meet (x y : Demand) : Demand := ⟨min x.peak y.peak, min x.net y.net⟩

def Usage.meet (x y : Usage) : Usage :=
  ⟨x.steps.meet y.steps, x.cells.meet y.cells, x.frames.meet y.frames⟩

theorem Usage.le_meet {u x y : Usage} (h : u.Le x) (k : u.Le y) : u.Le (x.meet y) := by
  simp only [Usage.Le, Usage.meet, Demand.Le, Demand.meet] at *
  omega

namespace Static
open Store

namespace LocalPrice

structure Prices where
  direct : Usage
  amortized : Usage
  next : Nat

/-- A potential increase is at most twice the number of added slots.
The bound applies even when a primitive acts under a product and a
sibling's account is opaque. The cell measure also includes logical size. -/
def restore (n : Nat) (u : Usage) : Usage :=
  ⟨⟨2*n + u.steps.peak, (↑(2*n) : Int) + u.steps.net⟩,
   ⟨3*n + u.cells.peak, (↑(3*n) : Int) + u.cells.net⟩, u.frames⟩

def choose (n next : Nat) (x y : Usage) : Prices := ⟨x.meet (restore n y), y, next⟩

structure Estimate where
  growth : Nat
  cost : Nat → Prices

private def fixed (u : Usage) : Estimate := ⟨0, fun n => ⟨u,u,n⟩⟩

/-- A standalone destruction returns unit. Under a product, the sibling
can retain all of the input size so the first rule below retains its bound. -/
private def afterPrimitive (n : Nat) (op : Op α β) : Nat :=
  match op with
  | .drop | .release => 0
  | _ => n + (primitive op).growth

/-- One traversal computes both estimates at every cut. A loop evaluates
the body once at its maximum starting size and composes the two prices
separately before comparing the resulting aggregate bounds. -/
def infer : {α β : Type} → Prog Op α β → Estimate
  | _, _, .skip | _, _, .swap | _, _, .unit | _, _, .ununit
  | _, _, .dist | _, _, .assoc | _, _, .inl | _, _, .inr => fixed .zero
  | _, _, .tick n => fixed (.tick n)
  | _, _, .prim op =>
    let a := primitive op
    ⟨a.growth, fun n => choose n (afterPrimitive n op) (a.cost n) (price n op)⟩
  | _, _, .seq x y =>
    let a := infer x
    let b := infer y
    ⟨a.growth + b.growth, fun n =>
      let l := a.cost n
      let r := b.cost l.next
      choose n r.next (l.direct.seq r.direct) (l.amortized.seq r.amortized)⟩
  | _, _, .first x =>
    let a := infer x
    ⟨a.growth, fun n => { a.cost n with next := n + a.growth }⟩
  | _, _, .branch x y =>
    let a := infer x
    let b := infer y
    ⟨max a.growth b.growth, fun n =>
      let l := a.cost n
      let r := b.cost n
      ⟨l.direct.join r.direct, l.amortized.join r.amortized, max l.next r.next⟩⟩
  | _, _, .loop visits body =>
    let a := infer body
    ⟨visits * a.growth, fun n =>
      let p := a.cost (n + (visits-1)*a.growth)
      choose n (n + visits*a.growth) (p.direct.times visits) (p.amortized.times visits)⟩
  | _, _, .call body =>
    let a := infer body
    ⟨a.growth, fun n =>
      let p := a.cost n
      ⟨p.direct.invoke, p.amortized.invoke, p.next⟩⟩

variable {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}

private theorem primitive_phi (op : Op α β) (a : α) (s : Nat) :
    (outputSize op).phi (sem op a s).1 ≤ (inputSize op).phi a + 2*(primitive op).growth := by
  cases op
  case edit e =>
    have same := congrArg (fun t => t.2.2.2) (e.same a)
    exact Nat.le_of_eq same
  case push =>
    simp only [sem, push]
    split <;> simp [inputSize, outputSize, primitive, bufferSize, Buffer.stock, Stock.ofSize] <;> omega
  case pushWord =>
    obtain ⟨b,x⟩ := a
    simp only [sem, push]
    split <;> simp [inputSize, outputSize, primitive, pair, wordSize, bufferSize, Buffer.stock,
      Stock.ofSize] <;> omega
  case request w =>
    obtain ⟨b,x⟩ := a
    simp only [sem, Buffer.reserve]
    split <;> (try split) <;>
      simp [inputSize, outputSize, primitive, pair, wordSize, sum, pendingSize, bufferSize, Pending.stock,
        Buffer.stock, Stock.ofSize] <;> omega
  case reserve w =>
    simp only [sem, Buffer.reserve]
    split <;> (try split) <;> cases w <;>
      simp [inputSize, outputSize, primitive, Static.fixed, sum, pendingSize, bufferSize, Pending.stock,
        Buffer.stock, Stock.ofSize] <;> omega
  case testLen =>
    simp only [sem]
    split <;> simp [inputSize, outputSize, sum]
  all_goals
    simp [inputSize, outputSize, primitive, Static.fixed, sem, pair, free, unitSize, pendingSize,
      bufferSize, savedSize, Buffer.stock, Buffer.empty, Buffer.ofList, Pending.stock, Stock.ofSize,
      Pending.finish, Pending.cancel, trim, write] <;> omega

structure Certified (i : Account α) (j : Account β) (a : α) (r : β × Usage)
    (growth : Nat) (p : Prices) : Prop where
  size : j.size r.1 ≤ i.size a + growth
  potential : j.phi r.1 ≤ i.phi a + 2*growth
  direct : r.2.Le p.direct
  amortized : Covered i j a r p.amortized

private theorem combine {a : α} {r : β × Usage} {g n next : Nat} {x y : Usage}
    (size : i.size a ≤ n) (pot : i.phi a ≤ 2*n) (hg : j.size r.1 ≤ i.size a + g)
    (hp : j.phi r.1 ≤ i.phi a + 2*g) (h : r.2.Le x) (k : Covered i j a r y) :
    Certified i j a r g (choose n next x y) := by
  refine ⟨hg, hp, Usage.le_meet h ?_, k⟩
  simp only [Covered, Funded] at k
  simp only [Usage.Le, Demand.Le, restore]
  exact ⟨by omega, by omega, k.2.2⟩

private theorem repeat_bound (step : α → Nat → α × Usage) (upper growth : Nat) (cost : Prices)
    (per : ∀ a s, i.size a ≤ upper → i.phi a ≤ 2*upper → Certified i i a (step a s) growth cost)
    (visits : Nat) (a : α) (s : Nat)
    (sizes : ∀ t, t < visits → i.size a + t*growth ≤ upper)
    (pots : ∀ t, t < visits → i.phi a + 2*(t*growth) ≤ 2*upper) :
    Certified i i a (Prog.iter step visits a s) (visits*growth)
      ⟨cost.direct.times visits, cost.amortized.times visits, upper + growth⟩ := by
  induction visits generalizing a s with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨Nat.le_refl _, Nat.le_refl _, .refl _, .refl .., .refl .., .refl _⟩
  | succ m ih =>
    have first := per a s (by simpa using sizes 0 (by omega)) (by simpa using pots 0 (by omega))
    have more := ih (step a s).1 ((step a s).2.cells.remaining s) (by
      intro t lt
      have := sizes (t+1) (by omega)
      rw [Nat.succ_mul t growth] at this
      have := first.size
      omega) (by
      intro t lt
      have := pots (t+1) (by omega)
      rw [Nat.succ_mul t growth] at this
      have := first.potential
      omega)
    simp only [Prog.iter, Prog.thenRun, Nat.succ_mul, Usage.times]
    exact ⟨by dsimp only; have := first.size; have := more.size; omega,
      by dsimp only; have := first.potential; have := more.potential; omega,
      Usage.seq_mono first.direct more.direct, first.amortized.seq more.amortized⟩

/-- The outgoing ceiling can be smaller than the initial size plus growth.
It must cover both the remaining length and the remaining potential. -/
structure Result (i : Account α) (j : Account β) (a : α) (r : β × Usage)
    (growth : Nat) (p : Prices) : Prop extends Certified i j a r growth p where
  nextSize : j.size r.1 ≤ p.next
  nextPhi : j.phi r.1 ≤ 2*p.next

private theorem propagate {a : α} {r : β × Usage} {g n : Nat} {p : Prices}
    (size : i.size a ≤ n) (pot : i.phi a ≤ 2*n) (c : Certified i j a r g p)
    (same : p.next = n + g) : Result i j a r g p := by
  have := c.size
  have := c.potential
  exact ⟨c, by omega, by omega⟩

theorem sound {p : Prog Op α β} (h : Shape i j p) (a : α) (s n : Nat)
    (size : i.size a ≤ n) (pot : i.phi a ≤ 2*n) :
    Result i j a (p.run sem a s) (infer p).growth ((infer p).cost n) := by
  induction h generalizing s n with
  | skip | tick | unit | ununit | inl | inr =>
    apply propagate size pot _ rfl
    exact ⟨Nat.le_refl _, Nat.le_refl _, .refl _, .refl .., .refl .., .refl _⟩
  | assoc =>
    apply propagate size pot _ rfl
    obtain ⟨⟨a,b⟩,c⟩ := a
    simp only [infer, fixed, Prog.run, pair, Nat.add_assoc]
    exact ⟨Nat.le_refl _, Nat.le_refl _, .refl _, .refl .., .refl .., .refl _⟩
  | swap =>
    apply propagate size pot _ rfl
    obtain ⟨a,b⟩ := a
    simp only [infer, fixed, Prog.run, pair, Nat.add_comm]
    exact ⟨Nat.le_refl _, Nat.le_refl _, .refl _, .refl .., .refl .., .refl _⟩
  | dist =>
    apply propagate size pot _ rfl
    obtain ⟨x,y⟩ := a
    cases x <;> exact ⟨Nat.le_refl _, Nat.le_refl _, .refl _, .refl .., .refl .., .refl _⟩
  | prim op =>
    have plain := primitive_sound op a s n size
    have c := combine (next := afterPrimitive n op) size pot plain.1 (primitive_phi op a s)
      plain.2 (price_sound op a s n size)
    cases op
    case drop | release => exact ⟨c, Nat.le_refl _, Nat.le_refl _⟩
    all_goals exact propagate size pot c rfl
  | @seq _ _ _ x y _ _ _ _ _ ih ik =>
    have l := ih a s n size pot
    have r := ik (x.run sem a s).1 ((x.run sem a s).2.cells.remaining s) _ l.nextSize l.nextPhi
    refine ⟨?_, r.nextSize, r.nextPhi⟩
    simp only [infer, Prog.run, Prog.thenRun]
    exact combine size pot (by dsimp only; have := l.size; have := r.size; omega)
      (by dsimp only; have := l.potential; have := r.potential; omega)
      (Usage.seq_mono l.direct r.direct) (l.amortized.seq r.amortized)
  | first _ ih =>
    apply propagate size pot _ rfl
    simp only [pair] at size pot
    have l := ih a.1 s n (by omega) (by omega)
    simp only [Prog.run, infer]
    exact ⟨by simp only [pair]; have := l.size; omega,
      by simp only [pair]; have := l.potential; omega,
      l.direct, l.amortized.first _ _⟩
  | branch _ _ ih ik =>
    cases a with
    | inl x =>
      have l := ih x s n size pot
      simp only [infer, Prog.run, Sum.elim_inl]
      refine ⟨?_, Nat.le_trans l.nextSize (Nat.le_max_left ..),
        Nat.le_trans l.nextPhi (Nat.mul_le_mul_left 2 (Nat.le_max_left ..))⟩
      exact ⟨by have := l.size; simp only [sum, Sum.elim_inl]; omega,
        by have := l.potential; simp only [sum, Sum.elim_inl]; omega,
        l.direct.trans (Usage.le_join_left ..), l.amortized.weaken (Usage.le_join_left ..)⟩
    | inr y =>
      have r := ik y s n size pot
      simp only [infer, Prog.run, Sum.elim_inr]
      refine ⟨?_, Nat.le_trans r.nextSize (Nat.le_max_right ..),
        Nat.le_trans r.nextPhi (Nat.mul_le_mul_left 2 (Nat.le_max_right ..))⟩
      exact ⟨by have := r.size; simp only [sum, Sum.elim_inr]; omega,
        by have := r.potential; simp only [sum, Sum.elim_inr]; omega,
        r.direct.trans (Usage.le_join_right ..), r.amortized.weaken (Usage.le_join_right ..)⟩
  | @loop _ body visits _ _ ih =>
    apply propagate size pot _ rfl
    let g := (infer body).growth
    let m := n + (visits-1)*g
    have loop := repeat_bound _ m g ((infer body).cost m)
      (fun a s h k => (ih a s m h k).toCertified)
      visits a s (by
        intro t ht
        exact Nat.add_le_add size (Nat.mul_le_mul_right g (by omega))) (by
        intro t ht
        have le := Nat.mul_le_mul_right g (show t ≤ visits-1 by omega)
        unfold m
        omega)
    exact combine size pot loop.size loop.potential loop.direct loop.amortized
  | call _ ih =>
    have l := ih a s n size pot
    exact ⟨⟨l.size, l.potential, Usage.invoke_mono l.direct, l.amortized.invoke⟩,
      l.nextSize, l.nextPhi⟩

end LocalPrice
end Static
end V2
