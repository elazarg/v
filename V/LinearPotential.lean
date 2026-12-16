import V.LinearBind
import V.ReservationSemantics
import V.LinearPrimitiveProgress

/- Amortized bounds for owners. They apply to the actual gated code and
   are optional. Losing an invariant leaves the ordinary flow usable. -/
namespace V.Linear.Potential
open Owned

theorem stock_le (a : Port) (x : a.El) :
    (stock a x).phi ≤ (stock a x).len ∧ (stock a x).len ≤ cells x - 1 := by
  induction a with
  | array =>
    change 2*x.data.size - x.capacity ≤ x.data.size ∧ x.data.size ≤ 1 + x.capacity - 1
    have := Buffer.fits x
    omega
  | pending =>
    change Pending at x
    cases x
    rename_i b w h
    change 2*(b.data.size + w) - b.capacity ≤ b.data.size + w ∧
      b.data.size + w ≤ 1 + b.capacity - 1
    omega
  | choice _ _ a b l r =>
    rcases x with u | v
    · exact l u
    · exact r v
  | pair a b l r =>
    have := l x.1
    have := r x.2
    change (stock a x.1).phi + (stock b x.2).phi ≤ (stock a x.1).len + (stock b x.2).len ∧
      (stock a x.1).len + (stock b x.2).len ≤ cells x.1 + cells x.2 - 1
    omega
  | void => exact Empty.elim x
  | walk | cell | sink => exact ⟨Nat.le_refl _, Nat.zero_le _⟩

theorem Bound.weaken {p w q z i j n g h : Nat} {u v : Stock}
    (b : Bound p w u v i j n g h) (hp : p ≤ q) (hw : w ≤ z) :
    Bound q z u v i j n g h := by
  unfold Bound at *
  omega

theorem Bound.seq {p w q z i j l n g h m r s : Nat} {u v t : Stock}
    (a : Bound p w u v i j n g h) (b : Bound q z v t j l m r s) :
    Bound (p+q) (w+z) u t i l (n + (m-g)) (r + (g-m)) (max h (j+s-i)) := by
  unfold Bound at *
  omega

theorem Bound.charge {p w i j n g h : Nat} {u v : Stock}
    (b : Bound p w u v i j n g h) (cost : Nat) :
    Bound (cost+p) w u v i j (cost+n) g h := by
  unfold Bound at *
  omega

open ReservationSemantics

private def imageStock (i : Image) := Stock.ofSize (i.data.size + i.pending.getD 0) i.capacity

private theorem project_stock (x : reservation.El) :
    stock reservation x = imageStock (project x) ∧ cells x = 1 + (project x).capacity := by
  rcases x with p | b | e
  · cases p; exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact e.elim

/-- The same proof covers spare capacity, copying and refusal. Growth
    requires c < n+w, hence n ≤ (2*n-c) + w even when copying is refused. -/
theorem request_bound (b : Buffer) (w s : Nat) (gate : Gate) (o : Outcome)
    (run : request b.data b.capacity s w gate = .ok o) :
    Bound (2 + 3*w) w (stock .array b) (imageStock o.image)
      (cells b) (1+o.image.capacity) o.need o.give o.peak := by
  have := b.fits
  change Bound _ _ (.ofSize b.data.size b.capacity) _ (1+b.capacity) _ _ _ _
  simp only [request] at run
  split at run
  · cases e : gate (2+w) <;> simp [e, Bind.bind, Except.bind, Pure.pure, Except.pure] at run
    subst o
    simp [Bound, imageStock, Stock.ofSize]
    omega
  · cases e : gate (2+w+b.data.size) <;> simp only [e, Bind.bind, Except.bind, Pure.pure, Except.pure] at run
    · contradiction
    split at run <;> cases run <;> simp [Bound, imageStock, Stock.ofSize] <;> omega

variable {k j : Nat} {a b c d : Port}

structure Estimate (f : Body k a b) where
  paid : Form k
  width : Form k
  valid : Valid f paid width

namespace Estimate

def skip : Estimate (a := a) (b := a) (Code.skip (k := k)) :=
  ⟨.const 0, .const 0, by
    intro xs x s gate r h
    cases h
    simp [Action.skip, Bound]⟩

def absurd : Estimate (a := .void) (b := a) (Code.absurd (k := k)) :=
  ⟨.const 0, .const 0, fun _ x => Empty.elim x⟩

def reserve (count : Operand k) : Estimate (a := .array) (b := reservation) (Code.reserve count) :=
  ⟨(Form.const 2).add ((Form.operand count).scale 3), .operand count, by
    intro xs x s gate r h
    have run := (reserve_adequate count xs x s gate).symm
    simp only [observe, h, Except.map] at run
    obtain ⟨val, size⟩ := project_stock r.val.out
    rw [val, size, Form.eval_add, Form.eval_const, Form.eval_scale, Form.eval_operand]
    exact request_bound x _ s gate _ run⟩

def fill (value : Operand k) : Estimate (a := .pending) (b := .array) (Code.fill value) :=
  ⟨.const 0, .const 0, by
    intro xs p s gate r h
    change Pending at p
    cases p
    cases h
    simp [Bound, stock, Owned.finish, Stock.ofSize, cells]
    exact Nat.le_refl _⟩

def cancel : Estimate (a := .pending) (b := .array) (Code.cancel (k := k)) :=
  ⟨.const 0, .const 0, by
    intro xs p s gate r h
    change Pending at p
    cases p
    cases h
    rename_i b n h
    change Bound _ _ (.ofSize (b.data.size+n) b.capacity) (.ofSize b.data.size b.capacity) (1+b.capacity) (1+b.capacity) 0 n 0
    simp [Bound, Stock.ofSize]
    omega⟩


variable {f : Body k a b} {g : Body k b c}

def seq (x : Estimate f) (y : Estimate g) : Estimate (a := a) (b := c) (f.seq g) :=
  ⟨x.paid.add y.paid, x.width.add y.width, by
    intro xs a s gate r h
    simp only [Code.seq, Code.runNext, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases e : f.run xs a s gate with
    | error => simp [e] at h
    | ok u =>
      rw [e] at h
      have l := x.valid xs a s gate u e
      cases t : g.run xs u.val.out (cells a + s - cells u.val.out)
          (fun n => gate (u.val.credit.request n)) with
      | error => simp [t] at h
      | ok v =>
        simp only [t] at h
        cases h
        rw [Form.eval_add, Form.eval_add]
        exact l.seq (y.valid _ _ _ _ _ t)⟩

def charge (x : Estimate f) (frames : Nat) (cost := 1) :
    Estimate (a := a) (b := b) (f.charge frames cost) :=
  ⟨(Form.const cost).add x.paid, x.width, by
    intro xs a s gate r h
    simp only [Code.charge, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases e : gate cost <;> simp only [e] at h
    · contradiction
    cases t : f.run xs a s (fun n => gate (cost+n)) with
    | error => simp [t] at h
    | ok u =>
      simp only [t] at h
      cases h
      rw [Form.eval_add, Form.eval_const]
      exact (x.valid _ _ _ _ _ t).charge cost⟩

def branch {g : Body k c b} {name tag : String} (x : Estimate f) (y : Estimate g) :
    Estimate (a := .choice name tag a c) (b := b) (Code.branch f g) :=
  ⟨x.paid.join y.paid, x.width.join y.width, by
    intro xs input s gate r h
    have p := Nat.max_le.mp (Form.eval_join x.paid y.paid 0 xs)
    have w := Nat.max_le.mp (Form.eval_join x.width y.width 0 xs)
    rcases input with l | m
    · cases e : f.run xs l s gate <;> simp only [Code.branch, e, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      · contradiction
      cases h
      exact (x.valid _ _ _ _ _ e).weaken p.1 w.1
    · cases e : g.run xs m s gate <;> simp only [Code.branch, e, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      · contradiction
      cases h
      exact (y.valid _ _ _ _ _ e).weaken p.2 w.2⟩

def withArgs (x : Estimate f) (args : Vector (Operand j) k) :
    Estimate (a := a) (b := b) (f.withArgs args) :=
  ⟨x.paid.pass args, x.width.pass args, by
    intro xs a s gate r h
    cases e : f.run (args.map (Operand.read xs)) a s gate <;> simp only [Code.withArgs, e, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    · contradiction
    cases h
    rw [Form.eval_pass, Form.eval_pass]
    exact x.valid _ _ _ _ _ e⟩

def transfer (x : Estimate f) {alt : Body k a b}
    (eq : ∀ xs a s gate, (alt.run xs a s gate).map Subtype.val =
      (f.run xs a s gate).map Subtype.val) : Estimate alt :=
  ⟨x.paid, x.width, by
    intro xs a s gate r h
    specialize eq xs a s gate
    cases e : f.run xs a s gate <;> simp [e, h, Except.map] at eq
    rw [eq]
    exact x.valid _ _ _ _ _ e⟩

def exportCall (fn : Function) (x : Estimate fn.body)
    (args : Vector (Operand j) fn.decl.params.length) :
    Estimate (a := fn.input) (b := fn.output) (fn.exportBody.call args) := by
  have same : ∀ xs a s gate, (fn.exportBody.run xs a s gate).map Subtype.val =
      (fn.body.run xs a s gate).map Subtype.val := by
    intro xs a s gate
    unfold Function.exportBody
    by_cases hm : fn.measures.isEmpty = true
    · rw [ite_eq_left hm]
    rw [ite_eq_right hm]
    simp only
    cases fn.body.run xs a s gate <;> rfl
  exact ((x.transfer same).withArgs args).charge 1


def first (x : Estimate f) (c : Port) : Estimate (Code.first (c := c) f) :=
  ⟨x.paid, x.width, by
    intro xs y s gate r h
    cases e : f.run xs y.1 s gate with
    | error => simp only [Code.first, Code.WithResult.discard, Code.WithResult.first,
        Code.WithResult.ofBody, e, Except.map, Bind.bind, Except.bind] at h; contradiction
    | ok u =>
      have source := x.valid _ _ _ _ _ e
      obtain ⟨v, ok, out, sz, _, need, give, _, _, peak, _⟩ := Code.first_preserves f y.2 e
      erw [ok] at h
      cases h
      rw [need, give, peak, sz, out]
      change Bound _ _ ((stock a y.1).add (stock c y.2)) ((stock b u.val.out).add (stock c y.2))
        (cells y.1 + cells y.2) _ _ _ _
      simp only [Bound, Stock.add] at *
      omega⟩

def second (x : Estimate f) (c : Port) : Estimate (Code.second (c := c) f) :=
  ⟨x.paid, x.width, by
    intro xs y s gate r h
    cases e : f.run xs y.2 s gate with
    | error => simp only [Code.second, Code.WithResult.discard, Code.WithResult.second,
        Code.WithResult.ofBody, e, Except.map, Bind.bind, Except.bind] at h; contradiction
    | ok u =>
      have source := x.valid _ _ _ _ _ e
      obtain ⟨v, ok, out, sz, _, need, give, _, _, peak, _⟩ := Code.second_preserves f y.1 e
      erw [ok] at h
      cases h
      rw [need, give, peak, sz, out]
      change Bound _ _ ((stock c y.1).add (stock a y.2)) ((stock c y.1).add (stock b u.val.out))
        (cells y.1 + cells y.2) _ _ _ _
      simp only [Bound, Stock.add] at *
      omega⟩

def together {g : Body k c d} (x : Estimate f) (y : Estimate g) :
    Estimate (Code.together f g) :=
  ((x.first c).seq (y.second b)).transfer (Code.run_together f g)

def swap : Estimate (Code.swap (k := k) (a := a) (b := b)) :=
  ⟨.const 0, .const 0, by
    intro xs pair s gate r h
    cases h
    change Bound _ _ ((stock a pair.1).add (stock b pair.2)) ((stock b pair.2).add (stock a pair.1))
      (cells pair.1 + cells pair.2) (cells pair.2 + cells pair.1) 0 0 0
    simp only [Bound, Stock.add]
    omega⟩

def left {name label : String} :
    Estimate (a := a) (b := .choice name label a b) (Code.left (k := k)) :=
  ⟨.const 0, .const 0, by
    intro xs owner s gate r h
    cases h
    change Bound _ _ (stock a owner) (stock a owner) (cells owner) (cells owner) 0 0 0
    simp [Bound]⟩

def right {name label : String} :
    Estimate (a := b) (b := .choice name label a b) (Code.right (k := k)) :=
  ⟨.const 0, .const 0, by
    intro xs owner s gate r h
    cases h
    change Bound _ _ (stock b owner) (stock b owner) (cells owner) (cells owner) 0 0 0
    simp [Bound]⟩


def testZero (op : Operand k) :
    Estimate (a := a) (b := .choice "test" "zero" a a) (Code.testZero op) :=
  ⟨.const 0, .const 0, by
    intro xs owner s gate r h
    simp only [Code.testZero] at h
    split at h <;> cases h <;>
      change Bound _ _ (stock a owner) (stock a owner) (cells owner) (cells owner) 0 0 0
    all_goals simp [Bound]⟩


private theorem close_bound (p w : Form (k+1)) (xs : Vector Word k) (val : Word)
    (cap : Operand k) (le : val.val ≤ (cap.read xs).val) (cost : Nat)
    {u v : Stock} {i j n g h : Nat}
    (b : Bound (p.eval 0 (extend val xs)) (w.eval 0 (extend val xs)) u v i j n g h) :
    Bound (((Form.const cost).add (p.pass (prices cap))).eval 0 xs)
      ((w.pass (prices cap)).eval 0 xs) u v i j (cost+n) g h := by
  simp only [Form.eval_add, Form.eval_const, Form.eval_pass]
  exact (b.weaken (p.monoWords _ (extend_le le)) (w.monoWords _ (extend_le le))).charge cost

def bindRange {body : Body (k+1) a b} (x : Estimate body)
    (read : Vector Word k → a.El → Word) (cap : Operand k)
    (bound : ∀ xs y, (read xs y).val ≤ (cap.read xs).val) (cost : Nat) (lo : Operand k)
    (low : ∀ xs y, (lo.read xs).val ≤ (read xs y).val) :
    Estimate (Code.bindRange read cap bound cost body lo low) :=
  ⟨(Form.const cost).add (x.paid.pass (prices cap)), x.width.pass (prices cap), by
    intro xs y s gate r h
    cases e : gate cost <;>
      simp only [Code.bindRange, Code.charge, e, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    · contradiction
    cases t : body.run (extend (read xs y) xs) y s (fun m => gate (cost+m)) <;> simp only [t] at h
    · contradiction
    cases h
    exact close_bound _ _ xs _ _ (bound xs y) cost (x.valid _ _ _ _ _ t)⟩

def bindTimed {body : Body (k+1) a b} (x : Estimate body)
    (cost : Nat) (read : Vector Word k → a.El → Timed Word cost) :
    Estimate (Code.bindTimed cost read body) :=
  ⟨(Form.const cost).add (x.paid.pass (prices Code.wordLimit)),
    x.width.pass (prices Code.wordLimit), by
    intro xs y s gate r h
    cases e : gate cost <;>
      simp only [Code.bindTimed, e, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    · contradiction
    cases t : body.run (extend (read xs y).val xs) y s (fun m => gate (cost+m)) <;> simp only [t] at h
    · contradiction
    cases h
    exact close_bound _ _ xs _ _ (Code.withinLimit _ xs) cost (x.valid _ _ _ _ _ t)⟩

end Estimate
end V.Linear.Potential
