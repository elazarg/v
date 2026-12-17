import V.Boundary
import V.Iteration

namespace V.Static
open Store
variable {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}

/-- A direct call site records the code inserted at that boundary. A
successful lookup leaves no choice of fallback implementation. -/
structure CallSite where
  sig : Named.Signature
  link : Providers → Prog Op sig.Input sig.Output
  selected : ∀ env f, env.lookup sig = some f → link env = f.code

/-- A proof-only description of the calls in a block. Completeness ties
the description to the actual linker, including both arms of a branch.
No list of calls is constructed or expanded at run time. -/
structure Calls {A : Type 1} (link : Providers → A) where
  has : CallSite → Prop
  complete : ∀ a b, (∀ c, has c → c.link a = c.link b) → link a = link b

namespace Calls

variable {A B C : Type 1}

def closed (v : A) : Calls (fun _ => v) :=
  ⟨fun _ => False, fun _ _ _ => rfl⟩

def single (c : CallSite) : Calls c.link :=
  ⟨fun s => s = c, fun _ _ same => same c rfl⟩

def map {x : Providers → A} (sx : Calls x) (f : A → B) :
    Calls (fun e => f (x e)) :=
  ⟨sx.has, fun a b same => congrArg f (sx.complete a b same)⟩

def join {x : Providers → A} {y : Providers → B} (sx : Calls x) (sy : Calls y)
    (f : A → B → C) : Calls (fun e => f (x e) (y e)) :=
  ⟨fun c => sx.has c ∨ sy.has c, fun a b same =>
    congr (congrArg f (sx.complete a b fun c h => same c (.inl h)))
      (sy.complete a b fun c h => same c (.inr h))⟩

end Calls

/-- Shared procedure bodies have a compositional summary. Each equality is
erased after checking, so a second use reuses the first price. `weight` is
only a heuristic for choosing between two proved bounds. -/
structure Block (i : Account α) (j : Account β) where
  code : Prog Op α β
  shape : Shape i j code
  growth : Nat
  plan : Offer
  weight : Nat
  correctGrowth : growth = (infer code).growth
  correctOffer : plan = offer code

  /-- Symbolic weight counts a published summary once, regardless of how
  much code it describes. Ordinary static pricing still uses `weight`. -/
  flowWeight : Nat
  summarize : Fact.Analysis
  /-- The original code is cached for direct execution. A different
  environment may replace any named call at its declared interface. -/
  link : Providers → Prog Op α β
  original : link .original = code
  portable : Allowance
  shaped : ∀ env, Shape i j (link env)
  priced : ∀ env, (costOf (link env)).Le portable
  covers : ∀ env n a s, Fact.Describes (summarize n) (i.view a)
    (j.view ((link env).run sem a s).1)
  calls : Calls link
  view : View link

namespace Block

def flow (p : Block i j) : Fact.Flow := p.summarize Fact.Analysis.allowance

theorem linked_describes (p : Block i j) (env : Providers) (a : α) (s : Nat) :
    Fact.Describes p.flow (i.view a) (j.view ((p.link env).run sem a s).1) :=
  p.covers env Fact.Analysis.allowance a s

theorem describes (p : Block i j) (a : α) (s : Nat) :
    Fact.Describes p.flow (i.view a) (j.view (p.code.run sem a s).1) := by
  simpa only [p.original] using p.linked_describes .original a s

/-- Package a closed implementation with its own proved transfer. The
proof only refers to `p.code`, so this freezes that implementation under
every provider environment. Open calls supply a separate uniform proof. -/
def withFlow (p : Block i j) (f : Fact.Flow)
    (h : ∀ a s, Fact.Describes f (i.view a) (j.view (p.code.run sem a s).1)) : Block i j :=
  { p with
    flowWeight := 1
    summarize := Fact.Analysis.single f
    link := fun _ => p.code
    original := rfl
    calls := .closed p.code
    view := .closed p.code
    portable := ⟨p.growth, p.plan⟩
    shaped := fun _ => p.shape
    priced := fun _ => by
      rw [p.correctGrowth, p.correctOffer]
      exact .refl _
    covers := fun _ n a s => Fact.Describes.single (h a s) n }

def leaf (p : Prog Op α β) (h : Shape i j p)
    (f : Fact.Flow := Fact.forget)
    (describes : ∀ a s, Fact.Describes f (i.view a) (j.view (p.run sem a s).1) :=
      by intro a s; exact Fact.forget_sound _ _) : Block i j :=
  ⟨p, h, (infer p).growth, offer p, 1, rfl, rfl, 1, Fact.Analysis.single f,
    fun _ => p, rfl, costOf p, fun _ => h, fun _ => .refl _,
    fun _ n a s => Fact.Describes.single (describes a s) n, .closed p, .closed p⟩

def skip : Block i i :=
  leaf .skip .skip Fact.Flow.same fun _ _ => Fact.Describes.same _

def tick (n : Nat) : Block i i :=
  leaf (.tick n) .tick Fact.Flow.same fun _ _ => Fact.Describes.same _

def prim (op : Op α β) : Block (inputSize op) (outputSize op) :=
  leaf (.prim op) (.prim op) (Transfer.primitive op) (Transfer.primitive_ok op)

def seq (x : Block i j) (y : Block j k) : Block i k :=
  ⟨.seq x.code y.code, .seq x.shape y.shape, x.growth + y.growth, x.plan.seq y.plan,
    1 + x.weight + y.weight, by rw [x.correctGrowth, y.correctGrowth, infer],
    by rw [x.correctOffer, y.correctOffer, offer],
    1 + x.flowWeight + y.flowWeight,
    Fact.Analysis.seq x.flowWeight y.flowWeight x.summarize y.summarize,
    fun env => .seq (x.link env) (y.link env),
    by rw [x.original, y.original], x.portable.seq y.portable,
    fun env => .seq (x.shaped env) (y.shaped env),
    fun env => (x.priced env).seq (y.priced env),
    fun env n a s =>
      let r := (x.link env).run sem a s
      Fact.Describes.seq (fun fuel => x.covers env fuel a s)
        (fun fuel => y.covers env fuel r.1 (r.2.cells.remaining s))
        x.flowWeight y.flowWeight n,
    x.calls.join y.calls Prog.seq,
    x.view.join y.view (fun p q => .seq p q) (by
      intro p q r t h k
      funext a s
      simp only [Prog.run, h, k])⟩

def first (x : Block i j) : Block (pair i k) (pair j k) :=
  ⟨.first x.code, .first x.shape, x.growth, x.plan, 1 + x.weight,
    by rw [x.correctGrowth, infer], by rw [x.correctOffer, offer],
    1 + x.flowWeight, Fact.Analysis.first x.summarize,
    fun env => .first (x.link env), by rw [x.original], x.portable,
    fun env => .first (x.shaped env), fun env => x.priced env,
    fun env n a s =>
      Fact.Describes.first (fun fuel => x.covers env fuel a.1 s) (k.view a.2) n,
    x.calls.map Prog.first,
    x.view.map (fun p => .first p) (by
      intro p q h
      funext a s
      simp only [Prog.run, h])⟩

def swap : Block (pair i j) (pair j i) :=
  leaf .swap .swap Fact.Flow.swap fun _ _ => Fact.Describes.swap _ _

def second (x : Block i j) : Block (pair k i) (pair k j) := .seq .swap (.seq (.first x) .swap)

def unit : Block i (pair i unitSize) :=
  leaf .unit .unit Fact.Flow.unit fun _ _ => Fact.Describes.unit _

def ununit : Block (pair i unitSize) i :=
  leaf .ununit .ununit Fact.Flow.ununit fun _ _ => Fact.Describes.ununit _

def dist : Block (pair (sum i j) k) (sum (pair i k) (pair j k)) :=
  leaf .dist .dist Fact.Flow.dist (by
    rintro ⟨x,y⟩ _
    cases x
    · exact Fact.Describes.distLeft _ _
    · exact Fact.Describes.distRight _ _)

def assoc : Block (pair (pair i j) k) (pair i (pair j k)) :=
  leaf .assoc .assoc Fact.Flow.assoc fun _ _ => Fact.Describes.assoc _ _ _

def inl : Block i (sum i j) :=
  leaf .inl .inl Fact.Flow.inl fun _ _ => Fact.Describes.inl _

def inr : Block j (sum i j) :=
  leaf .inr .inr Fact.Flow.inr fun _ _ => Fact.Describes.inr _

def branch (x : Block i k) (y : Block j k) : Block (sum i j) k :=
  ⟨.branch x.code y.code, .branch x.shape y.shape, max x.growth y.growth, x.plan.join y.plan,
    1 + x.weight + y.weight, by rw [x.correctGrowth, y.correctGrowth, infer],
    by rw [x.correctOffer, y.correctOffer, offer],
    1 + x.flowWeight + y.flowWeight,
    Fact.Analysis.branch x.flowWeight y.flowWeight x.summarize y.summarize,
    fun env => .branch (x.link env) (y.link env),
    by rw [x.original, y.original], x.portable.join y.portable,
    fun env => .branch (x.shaped env) (y.shaped env),
    fun env => (x.priced env).join (y.priced env), by
      rintro env n (a|b) s
      · exact Fact.Describes.branchLeft (fun fuel => x.covers env fuel a s) y.summarize
          x.flowWeight y.flowWeight n
      · exact Fact.Describes.branchRight (fun fuel => y.covers env fuel b s) x.summarize
          x.flowWeight y.flowWeight n,
    x.calls.join y.calls Prog.branch,
    x.view.join y.view (fun p q => .branch p q) (by
      intro p q r t h k
      funext a s
      simp only [Prog.run, h, k])⟩

def loop (n : Nat) (x : Block i i) : Block i i :=
  ⟨.loop n x.code, .loop x.shape, n * x.growth, x.plan.times n, 1 + x.weight,
    by rw [x.correctGrowth, infer], by rw [x.correctOffer, offer],
    1 + n * x.flowWeight, Fact.Analysis.loop n x.summarize,
    fun env => .loop n (x.link env), by rw [x.original], x.portable.times n,
    fun env => .loop (x.shaped env), fun env => (x.priced env).times n,
    fun env => Fact.Analysis.loop_sound i.view ((x.link env).run sem) x.summarize
      (x.covers env) n,
    x.calls.map (Prog.loop n),
    x.view.map (fun p => .loop n p) (by
      intro p q h
      funext a s
      simp only [Prog.run, h])⟩

def call (x : Block i j) : Block i j :=
  ⟨.call x.code, .call x.shape, x.growth, x.plan.invoke, 1 + x.weight,
    by rw [x.correctGrowth, infer], by rw [x.correctOffer, offer],
    1 + x.flowWeight, Fact.Analysis.call x.summarize,
    fun env => .call (x.link env), by rw [x.original], x.portable.invoke,
    fun env => .call (x.shaped env), fun env => (x.priced env).invoke,
    fun env n a s => Fact.Describes.call (fun fuel => x.covers env fuel a s) n,
    x.calls.map Prog.call,
    x.view.map (fun p => .call p) (by
      intro p q h
      funext a s
      simp only [Prog.run, h])⟩

end Block

def Block.sizeQuote (p : Block unitSize j) : Usage := (infer p.code).cost 0

theorem primitive_sound (op : Op α β) (a : α) (s n : Nat) (size : (inputSize op).size a ≤ n) :
    let r := sem op a s
    (outputSize op).size r.1 ≤ (inputSize op).size a + (primitive op).growth ∧
      r.2.Le ((primitive op).cost n) := by
  cases op
  case edit e =>
    have same := congrArg Prod.fst (e.same a)
    have charge := Nat.le_trans (e.paid a) (e.mono size)
    simp only [Account.totals] at same
    simp [sem, primitive, inputSize, outputSize, same, Usage.tick, Demand.ofGate,
      Usage.Le, Demand.Le] <;> omega
  case pushWord =>
    obtain ⟨b,x⟩ := a
    have := b.fits
    simp only [sem, inputSize, outputSize, primitive, push, bufferSize, pair, wordSize] at *
    split <;> simp [Usage.Le, Demand.Le, Usage.tick, Demand.ofGate, Demand.zero] <;> omega
  case request w =>
    obtain ⟨b,x⟩ := a
    have := b.fits
    simp only [sem, inputSize, outputSize, primitive, bufferSize, pair, wordSize,
      Buffer.reserve, Buffer.reserveUsage, sum] at *
    split <;> (try split) <;>
      simp [pendingSize, Usage.Le, Demand.Le, Usage.tick, Demand.zero, Demand.ofGate] <;> omega
  case write =>
    simp [sem, inputSize, outputSize, primitive, write, pair, free, bufferSize, pendingSize,
      fixed, Usage.Le.refl]
  case push =>
    have := a.fits
    simp only [sem, inputSize, outputSize, primitive, push, bufferSize] at *
    split <;> simp only [List.length_append, List.length_cons, List.length_nil, Usage.Le,
      Demand.Le, Usage.tick, Demand.ofGate, Demand.zero] <;> omega
  case reserve w =>
    have := a.fits
    simp only [inputSize, outputSize, sem, bufferSize] at *
    cases w with
    | zero =>
      simp [primitive, fixed, Buffer.reserve, Buffer.reserveUsage, this, sum, pendingSize,
        Usage.Le.refl]
    | succ w =>
      simp only [primitive, Buffer.reserve, Buffer.reserveUsage, sum]
      split <;> (try split) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, pendingSize, Usage.Le, Demand.Le, Usage.tick, Demand.zero,
          Demand.ofGate] <;> omega
  case testLen =>
    simp only [primitive, sem, outputSize, inputSize, fixed, sum]
    split <;> exact ⟨Nat.le_refl _, .refl _⟩
  case loanGate =>
    simp only [inputSize, outputSize, sem, primitive, bufferSize, Usage.Le, Demand.Le,
      Demand.ofGate] at *
    split <;> omega
  all_goals
    simp [primitive, inputSize, outputSize, sem, fixed, unitSize, bufferSize, pendingSize,
      savedSize, pair, Buffer.empty, Buffer.ofList, Buffer.cells, Pending.finish, Pending.cancel,
      Pending.cancelUsage, Pending.finishUsage, trim, Usage.Le, Demand.Le, Usage.zero, Demand.zero,
      release, Demand.ofGate] <;> omega

private theorem loop_sound (step : α → Nat → α × Usage) (maxSize growth : Nat) (cost : Usage)
    (per : ∀ a s, i.size a ≤ maxSize →
      i.size (step a s).1 ≤ i.size a + growth ∧ (step a s).2.Le cost)
    (visits : Nat) (a : α) (s : Nat)
    (room : ∀ t, t < visits → i.size a + t*growth ≤ maxSize) :
    i.size (Prog.iter step visits a s).1 ≤ i.size a + visits*growth ∧
      (Prog.iter step visits a s).2.Le (cost.times visits) := by
  induction visits generalizing a s with
  | zero => exact ⟨by simp [Prog.iter], .refl _⟩
  | succ m ih =>
    obtain ⟨grown, usage⟩ := per a s (by simpa using room 0 (by omega))
    have next : ∀ t, t < m → i.size (step a s).1 + t*growth ≤ maxSize := by
      intro t lt
      have bound := room (t+1) (by omega)
      rw [Nat.succ_mul] at bound
      omega
    obtain ⟨more, rest⟩ := ih (step a s).1 ((step a s).2.cells.remaining s) next
    simp only [Prog.iter, Prog.thenRun, Nat.succ_mul, Usage.times]
    exact ⟨by omega, Usage.seq_mono usage rest⟩

theorem Shape.sound {p : Prog Op α β} (h : Shape i j p) (a : α) (s n : Nat) (size : i.size a ≤ n) :
    let r := p.run sem a s
    j.size r.1 ≤ i.size a + (infer p).growth ∧ r.2.Le ((infer p).cost n) := by
  induction h generalizing n s with
  | skip | unit | ununit | tick | inl | inr =>
    exact ⟨Nat.le_refl _, .refl _⟩
  | assoc =>
    obtain ⟨⟨a,b⟩,c⟩ := a
    simp only [infer, Prog.run, fixed, pair, Nat.add_assoc]
    exact ⟨Nat.le_refl _, .refl _⟩
  | swap =>
    simp only [infer, Prog.run, fixed, pair]
    exact ⟨by omega, .refl _⟩
  | dist =>
    obtain ⟨x, y⟩ := a
    cases x <;> exact ⟨Nat.le_refl _, .refl _⟩
  | prim op => exact primitive_sound op a s n size
  | @seq _ _ _ x y _ _ _ _ _ ih ik =>
    obtain ⟨grow, first⟩ := ih a s n size
    obtain ⟨grow', last⟩ := ik (x.run sem a s).1 ((x.run sem a s).2.cells.remaining s)
      (n + (infer x).growth) (by omega)
    simp only [infer, Prog.run, Prog.thenRun]
    exact ⟨by omega, Usage.seq_mono first last⟩
  | first _ ih =>
    simp only [pair] at size
    obtain ⟨grow, bound⟩ := ih a.1 s n (by omega)
    simp only [Prog.run, infer, pair]
    exact ⟨by omega, bound⟩
  | branch _ _ ih ik =>
    cases a with
    | inl x =>
      obtain ⟨grow, bound⟩ := ih x s n size
      simp only [Prog.run, infer, sum, Sum.elim_inl]
      exact ⟨by omega, bound.trans (Usage.le_join_left ..)⟩
    | inr y =>
      obtain ⟨grow, bound⟩ := ik y s n size
      simp only [Prog.run, infer, sum, Sum.elim_inr]
      exact ⟨by omega, bound.trans (Usage.le_join_right ..)⟩
  | @loop _ body visits _ _ ih =>
    simp only [Prog.run, infer]
    apply loop_sound _ (n + (visits-1)*(infer body).growth) _ _ (fun a s => ih a s _) _ _ _
    intro t lt
    exact Nat.add_le_add size (Nat.mul_le_mul_right _ (by omega))
  | call _ ih =>
    obtain ⟨grow, bound⟩ := ih a s n size
    exact ⟨grow, Usage.invoke_mono bound⟩

theorem Block.sound (p : Block i j) (a : α) (s n : Nat) (size : i.size a ≤ n) :
    (p.code.run sem a s).2.Le ((infer p.code).cost n) := (p.shape.sound a s n size).2

theorem Block.sizeQuote_sound (p : Block unitSize j) (s : Nat) :
    (p.code.run sem () s).2.Le p.sizeQuote := p.sound () s 0 (Nat.le_refl _)

end V.Static
