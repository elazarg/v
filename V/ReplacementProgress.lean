import V.Replacement
import V.LinearLocalPrice

namespace V.Linear
namespace Form

-- Stay in the checker's coefficient order. A pointwise inequality alone
-- would not imply that a client's published progress check still passes.
variable {p q r t : Form k}

private theorem coefficients :
    p.dominated q = true ↔ p.base ≤ q.base ∧ p.cap ≤ q.cap ∧
      ∀ i : Fin k, p.weights[i.val] ≤ q.weights[i.val] := by
  simp [dominated, List.all_eq_true, List.mem_finRange, and_assoc]

theorem dominated_refl (p : Form k) : p.dominated p = true := by
  simp [coefficients]

theorem dominated_trans (h : p.dominated q = true) (g : q.dominated r = true) :
    p.dominated r = true := by
  obtain ⟨a, b, c⟩ := coefficients.mp h
  obtain ⟨d, e, f⟩ := coefficients.mp g
  exact coefficients.mpr ⟨Nat.le_trans a d, Nat.le_trans b e, fun i => Nat.le_trans (c i) (f i)⟩

private theorem add_mono (h : p.dominated q = true) (g : r.dominated t = true) :
    (p.add r).dominated (q.add t) = true := by
  obtain ⟨a, b, c⟩ := coefficients.mp h
  obtain ⟨d, e, f⟩ := coefficients.mp g
  simp only [coefficients, add, Vector.getElem_ofFn]
  exact ⟨Nat.add_le_add a d, Nat.add_le_add b e, fun i => Nat.add_le_add (c i) (f i)⟩

private theorem scale_mono {n m : Nat} (h : n ≤ m) (p : Form k) :
    (p.scale n).dominated (p.scale m) = true := by
  simp only [coefficients, scale, Vector.getElem_ofFn]
  exact ⟨Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h, fun _ => Nat.mul_le_mul_right _ h⟩

private theorem after_mono (h : p.dominated q = true) (growth : Form k) :
    (p.after growth).dominated (q.after growth) = true :=
  add_mono h (scale_mono (coefficients.mp h).2.1 _)

theorem join_mono (h : p.dominated q = true) (g : r.dominated t = true) :
    (p.join r).dominated (q.join t) = true := by
  have both : ∀ {a b c d : Nat}, a ≤ b → c ≤ d → max a c ≤ max b d := by intros; omega
  obtain ⟨a, b, c⟩ := coefficients.mp h
  obtain ⟨d, e, f⟩ := coefficients.mp g
  simp only [coefficients, join, Vector.getElem_ofFn]
  exact ⟨both a d, both b e, fun i => both (c i) (f i)⟩

theorem price_mono (h : p.dominated q = true) (args : Rates k j) :
    (p.price args).dominated (q.price args) = true := by
  obtain ⟨a, b, c⟩ := coefficients.mp h
  unfold price
  induction List.finRange k with
  | nil => exact coefficients.mpr ⟨a, b, fun _ => Nat.le_refl _⟩
  | cons i is ih =>
    have skipZero (a b : Form j) (n : Nat) :
        (if n = 0 then b else (a.scale n).add b) = (a.scale n).add b := by
      split
      · subst n
        cases b
        simp [add, scale]
      · rfl
    simp only [List.foldr_cons, skipZero] at ih ⊢
    exact add_mono (scale_mono (c i) _) ih

theorem pass_mono (h : p.dominated q = true) (args : Vector (Operand j) k) :
    (p.pass args).dominated (q.pass args) = true :=
  price_mono h (fun i => .operand args[i.val])

/-- If the continuation no longer needs space, the checker drops the
    growth term entirely. In either case the old allowance suffices. -/
theorem thenSpace_mono (h : p.dominated q = true) (g : r.dominated t = true)
    (growth : Unit → Form k) :
    (p.thenSpace growth r).dominated (q.thenSpace growth t) = true := by
  unfold thenSpace
  by_cases zero : t.dominated (.const 0) = true
  · simpa only [zero, dominated_trans g zero, ite_true] using h
  rw [ite_eq_right zero]
  split
  · refine dominated_trans h ?_
    simp only [coefficients, join, Vector.getElem_ofFn]
    exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, fun _ => Nat.le_max_left _ _⟩
  · exact join_mono h (add_mono (dominated_refl _) (after_mono g _))

private theorem scratch_mono (h : p.dominated q = true) (g : r.dominated t = true) :
    (Code.Ready.scratchSpace p r).dominated (Code.Ready.scratchSpace q t) = true := by
  simp only [Code.Ready.scratchSpace, Bool.and_eq_true]
  split
  · simp [coefficients, const]
  · rename_i needed
    split
    · rename_i zero
      exact False.elim (needed ⟨dominated_trans h zero.1, dominated_trans g zero.2⟩)
    · exact add_mono (dominated_refl _) (after_mono h _)

private theorem reuse_mono (h : p.dominated q = true) :
    (Code.reuse p).dominated (Code.reuse q) = true := by
  obtain ⟨base, rest⟩ := coefficients.mp h
  exact coefficients.mpr ⟨Nat.sub_le_sub_right base _, rest⟩

end Form

namespace Elaborated

open Potential

private def addBudget (x y : Budget k) : Budget k :=
  ⟨x.paid.add y.paid, x.width.add y.width⟩

private def joinBudget (x y : Budget k) : Budget k :=
  ⟨x.paid.join y.paid, x.width.join y.width⟩

private theorem seq_budget (u : Elaborated k a b) (v : Elaborated k b c) :
    (u.seq v).budget = (do return addBudget (← u.budget) (← v.budget)) := by
  simp only [seq, combine, budget]
  cases u.estimate <;> cases v.estimate <;> rfl

private theorem together_budget (u : Elaborated k a b) (v : Elaborated k c d) :
    (u.together v).budget = (do return addBudget (← u.budget) (← v.budget)) := by
  simp only [together, combine, budget]
  cases u.estimate <;> cases v.estimate <;> rfl

private theorem branch_budget (u : Elaborated k a b) (v : Elaborated k c b) (name label : String) :
    (u.branch (name := name) (label := label) v).budget =
      (do return joinBudget (← u.budget) (← v.budget)) := by
  simp only [branch, combine, budget]
  cases u.estimate <;> cases v.estimate <;> rfl

private theorem charge_budget (u : Elaborated k a b) (frames : Nat) :
    (u.charge frames).budget = u.budget.map fun x => ⟨(Form.const 1).add x.paid, x.width⟩ := by
  simp only [charge, map, budget]
  cases u.estimate <;> rfl

private theorem first_budget (u : Elaborated k a b) (c : Port) :
    (u.first c).budget = u.budget := by
  simp only [first, map, budget]
  cases u.estimate <;> rfl

private theorem second_budget (u : Elaborated k a b) (c : Port) :
    (u.second c).budget = u.budget := by
  simp only [second, map, budget]
  cases u.estimate <;> rfl

private def closeBudget (cost : Nat) (cap : Operand k) (x : Budget (k+1)) : Budget k :=
  ⟨(Form.const cost).add (x.paid.pass (prices cap)), x.width.pass (prices cap)⟩

private theorem range_budget (u : Elaborated (k+1) a b)
    (read : Vector Word k → a.El → Word) (cap : Operand k)
    (bound : ∀ xs x, (read xs x).val ≤ (cap.read xs).val) (cost : Nat) (lo : Operand k)
    (low : ∀ xs x, (lo.read xs).val ≤ (read xs x).val) :
    (u.bindRange read cap bound cost lo low).budget = u.budget.map (closeBudget cost cap) := by
  simp only [bindRange, map, budget]
  cases u.estimate <;> rfl

private theorem timed_budget (u : Elaborated (k+1) a b) (cost : Nat)
    (read : Vector Word k → a.El → Timed Word cost) :
    (u.bindTimed cost read).budget = u.budget.map (closeBudget cost Code.wordLimit) := by
  simp only [bindTimed, map, budget]
  cases u.estimate <;> rfl

private theorem reprice_data (u : Elaborated k a b) :
    u.reprice.code.flow = (u.budget.map (fun x => x.price.refineFlow u.code.flow)).getD u.code.flow ∧
    u.reprice.requiredSpace = u.requiredSpace ∧ u.reprice.budget = u.budget := by
  unfold reprice
  split <;> rename_i h <;> simp only [budget, h] <;> (repeat' first | rfl | constructor)

/-- Recompiling against the candidate preserves the flow and can reduce
    the inferred allowance. The reference client is the first argument. -/
structure Refines (u v : Elaborated k a b) : Prop where
  same : u.code.flow = v.code.flow
  space : v.requiredSpace.dominated u.requiredSpace = true
  costs : u.budget = v.budget

namespace Refines

variable {u v : Elaborated k a b}

theorem refl (u : Elaborated k a b) : u.Refines u := ⟨rfl, Form.dominated_refl _, rfl⟩

theorem trans {w : Elaborated k a b} (h : u.Refines v) (g : v.Refines w) : u.Refines w :=
  ⟨h.same.trans g.same, Form.dominated_trans g.space h.space, h.costs.trans g.costs⟩

theorem portable (h : u.Refines v) : Code.PortableAt u.code v.code u.requiredSpace :=
  ⟨h.same, u.ready, v.ready.weaken (Form.eval_le_of_dominated h.space)⟩

theorem seq {p q : Elaborated k b c} (h : u.Refines v) (g : p.Refines q) :
    (u.seq p).Refines (v.seq q) := by
  refine ⟨(h.portable.seq g.portable).same, ?_, by
    rw [seq_budget, seq_budget, h.costs, g.costs]⟩
  simp only [Elaborated.seq, combine, h.same]
  exact Form.thenSpace_mono h.space g.space _

theorem reprice (h : u.Refines v) : u.reprice.Refines v.reprice := by
  obtain ⟨fu, su, bu⟩ := reprice_data u
  obtain ⟨fv, sv, bv⟩ := reprice_data v
  exact ⟨by rw [fu, fv, h.costs, h.same], by rw [su, sv]; exact h.space,
    bu.trans (h.costs.trans bv.symm)⟩

/-- Substitution commutes with the actual choice between ordinary and
    amortized bounds, including when only one component improves. -/
theorem pricedSeq {p q : Elaborated k b c} (h : u.Refines v) (g : p.Refines q) :
    (u.pricedSeq p).Refines (v.pricedSeq q) := by
  simp only [Elaborated.pricedSeq, h.costs, g.costs]
  split
  · exact (h.seq g).reprice
  · exact h.seq g

theorem branch {p q : Elaborated k c b} (h : u.Refines v) (g : p.Refines q)
    (name label : String) :
    (u.branch (name := name) (label := label) p).Refines (v.branch q) :=
  ⟨(h.portable.branch g.portable).same, Form.join_mono h.space g.space,
    by rw [branch_budget, branch_budget, h.costs, g.costs]⟩

theorem charge (h : u.Refines v) (frames : Nat) :
    (u.charge frames).Refines (v.charge frames) :=
  ⟨(h.portable.charge frames).same, h.space, by rw [charge_budget, charge_budget, h.costs]⟩

theorem first (h : u.Refines v) (c : Port) :
    (u.first c).Refines (v.first c) :=
  ⟨h.portable.first.same, h.space, by rw [first_budget, first_budget, h.costs]⟩

theorem second (h : u.Refines v) (c : Port) :
    (u.second c).Refines (v.second c) :=
  ⟨h.portable.second.same, h.space, by rw [second_budget, second_budget, h.costs]⟩

theorem together {p q : Elaborated k c d} (h : u.Refines v) (g : p.Refines q) :
    (u.together p).Refines (v.together q) := by
  refine ⟨(h.portable.together g.portable).same, ?_, by
    rw [together_budget, together_budget, h.costs, g.costs]⟩
  have first := (h.portable.first (c := c)).same
  simp only [Elaborated.together, combine, first]
  exact Form.thenSpace_mono h.space g.space _

theorem takeWord {u v : Elaborated (k+1) a b} (h : u.Refines v) :
    (u.map (Code.takeWord u.code) Code.Ready.takeWord).Refines
      (v.map (Code.takeWord v.code) Code.Ready.takeWord) :=
  ⟨by simp only [map, Code.takeWord, Code.bindWord, Code.bindRange, Code.charge,
      Code.releaseOne, h.same], Form.pass_mono (Form.reuse_mono h.space) _, rfl⟩

theorem bindRange {u v : Elaborated (k+1) a b} (h : u.Refines v)
    (read : Vector Word k → a.El → Word) (cap : Operand k)
    (bound : ∀ xs x, (read xs x).val ≤ (cap.read xs).val) (cost : Nat) (lo : Operand k)
    (low : ∀ xs x, (lo.read xs).val ≤ (read xs x).val) :
    (u.bindRange read cap bound cost lo low).Refines (v.bindRange read cap bound cost lo low) :=
  ⟨by simp only [Elaborated.bindRange, map, Code.bindRange, Code.charge, h.same],
    Form.pass_mono h.space _, by rw [range_budget, range_budget, h.costs]⟩

theorem bindLocal {u v : Elaborated (k+1) a b} (h : u.Refines v)
    (w : LocalWord k a) (mode : Code.ExtentBound) (cost : Nat) :
    (w.bind mode cost u).Refines (w.bind mode cost v) := by
  unfold LocalWord.bind
  split
  · exact h.bindRange ..
  · exact h.bindRange ..
  · rename_i rate le _
    let close (x : Budget (k+1)) : Budget k :=
      ⟨(Form.const cost).add (x.paid.price (localRates rate)), x.width.price (localRates rate)⟩
    have prices (t : Elaborated (k+1) a b) :
        (t.map (Code.bindPrice w rate le cost t.code) Code.Ready.bindPrice
          (t.estimate.map (·.bindPrice w rate le cost))).budget = t.budget.map close := by
      simp only [map, budget]
      cases t.estimate <;> rfl
    exact ⟨by simp only [map, Code.bindPrice, Code.charge, h.same],
      Form.price_mono h.space _, by rw [prices, prices, h.costs]⟩

/-- Either helper may choose its own path and result. At a common
    price the continuation receives the same full-range word assumption. -/
theorem bindTimed {u v : Elaborated (k+1) a b} (h : u.Refines v) (cost : Nat)
    (left right : Vector Word k → a.El → Timed Word cost) :
    (u.bindTimed cost left).Refines (v.bindTimed cost right) :=
  ⟨by simp only [Elaborated.bindTimed, map, Code.bindTimed, h.same],
    Form.pass_mono h.space _, by rw [timed_budget, timed_budget, h.costs]⟩

theorem scratch {p q : Elaborated k (.pair .array a) (.pair .array b)}
    (h : p.Refines q) (fallback : u.Refines v) :
    (p.combine u (Code.reclaim (Code.scratch p.code u.code))
      (fun r t => (r.scratch t).reclaim)).Refines
    (q.combine v (Code.reclaim (Code.scratch q.code v.code))
      (fun r t => (r.scratch t).reclaim)) :=
  ⟨by simp only [combine, Code.reclaim, Code.scratch, Code.seq, Code.charge, h.same,
      fallback.same], Form.scratch_mono h.space fallback.space, rfl⟩

/-- A wrapper can republish its original amortized clause after relinking. -/
theorem checkAmortized {names : List String} {u v : Elaborated names.length a b}
    (h : u.Refines v) {claim : Option (Expr × Expr)} {old}
    (ok : u.checkAmortized names claim = .ok old) :
    ∃ new, v.checkAmortized names claim = .ok new ∧ new.val = old.val := by
  unfold Elaborated.checkAmortized at ok ⊢
  cases left : Budget.check names (u.charge 1).budget claim with
  | error => simp [left, bind, Except.bind] at ok
  | ok cap =>
    simp only [left, bind, Except.bind, pure, Except.pure] at ok
    cases ok
    have same := (h.charge 1).costs
    obtain ⟨other, checked, eq⟩ := transfer same left
    simp only [checked, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl, eq⟩
where
  transfer {x y : Option (Budget names.length)} {value}
      (eq : x = y) (checked : Budget.check names x claim = .ok value) :
      ∃ other, Budget.check names y claim = .ok other ∧ other.val = value.val := by
    subst y
    exact ⟨value, checked, rfl⟩

/-- Preserve success of the actual progress check, with the same
    published cap. A previously rejected declaration can become valid. -/
theorem checkProgress {names : List String} {u v : Elaborated names.length a b}
    (h : u.Refines v) {claim : Option Expr} {old}
    (ok : u.checkProgress names claim = .ok old) :
    ∃ new, v.checkProgress names claim = .ok new ∧ new.val = old.val := by
  cases claim with
  | none =>
    simp [Elaborated.checkProgress, pure, Except.pure] at ok ⊢
    cases ok
    rfl
  | some expr =>
    simp only [Elaborated.checkProgress] at ok ⊢
    cases he : compileCap names expr with
    | error err => simp [he, bind, Except.bind] at ok
    | ok cap =>
      rw [he] at ok
      simp only [bind, Except.bind] at ok ⊢
      split at ok
      · rename_i fits
        rw [dite_eq_left (Form.dominated_trans h.space fits)]
        cases ok
        exact ⟨_, rfl, rfl⟩
      · contradiction

end Refines
end Elaborated

namespace Replacement

private theorem contract_data (f : Function)
    (d : Interface f.decl.params.length)
    (ok : d.Conforms (a := f.input) (out := f.output) (f.body.charge 1))
    {r : Form f.decl.params.length} (pub : d.progress = some r)
    (args : Vector (Operand k) f.decl.params.length) :
    let call := Elaborated.contract f d ok args
    call.code.flow = (d.flow f.output).pass args ∧ call.requiredSpace = r.pass args ∧
      call.budget = d.amortized.map (·.pass args) := by
  simp only [Elaborated.contract]
  split
  · rename_i t ht
    cases Option.some.inj (ht.symm.trans pub)
    exact ⟨rfl, rfl, d.linkEstimate_budget ok args⟩
  · simp_all

private theorem admitted {d e : Interface j} {q : Body j a b}
    {ok : e.Conforms q} {r : Form j} {pub : d.progress = some r} {names : List String} {proof}
    (checked : d.admitReplacement e ok pub names = .ok proof) :
    ∃ t, e.progress = some t ∧ t.dominated r = true ∧ d = {e with progress := d.progress} := by
  unfold Interface.admitReplacement at checked
  split at checked
  · contradiction
  · rename_i t ht
    split at checked
    · rename_i fits
      split at checked
      · exact ⟨t, ht, fits, by assumption⟩
      · contradiction
    · contradiction

private theorem bind_ok {e : Except String α} {f : α → Except String β} {y : β}
    (h : (e >>= f) = .ok y) : ∃ x, e = .ok x ∧ f x = .ok y := by
  cases e with
  | error => contradiction
  | ok x => exact ⟨x, rfl, h⟩

private theorem compare_ok {p q : Provider j a b} {names : List String} {result}
    (checked : compare p q names = .ok result) :
    ∃ r t, p.spec.progress = some r ∧ q.spec.progress = some t ∧ t.dominated r = true ∧
      p.spec.flow b = q.spec.flow b ∧ p.spec.amortized = q.spec.amortized := by
  unfold compare at checked
  split at checked
  · contradiction
  · rename_i r pub
    obtain ⟨_, h, _⟩ := bind_ok checked
    obtain ⟨t, pub', fits, same⟩ := admitted h
    exact ⟨r, t, pub, pub', fits, by rw [same]; exact ⟨rfl, rfl⟩⟩

private theorem align {p : Provider j a b} {q : Provider i c d}
    (arity : i = j) (input : c = a) (output : d = b)
    {names : List String} {result}
    (checked : compare p (arity ▸ input ▸ output ▸ q) names = .ok result)
    (args : Vector (Operand k) j) :
    ∃ r t, p.spec.progress = some r ∧ q.spec.progress = some t ∧
      (t.pass (arity.symm ▸ args)).dominated (r.pass args) = true ∧
      (p.spec.flow b).pass args = (q.spec.flow d).pass (arity.symm ▸ args) ∧
      p.spec.amortized.map (·.pass args) = q.spec.amortized.map (·.pass (arity.symm ▸ args)) := by
  subst i c d
  obtain ⟨r, t, pub, pub', fits, same, costs⟩ := compare_ok checked
  exact ⟨r, t, pub, pub', Form.pass_mono fits args, by rw [same], by rw [costs]⟩

private theorem cast_refines {u : Elaborated k a b} {v : Elaborated k c d}
    (input : c = a) (output : d = b)
    (same : u.code.flow = v.code.flow)
    (space : v.requiredSpace.dominated u.requiredSpace = true) (costs : u.budget = v.budget) :
    u.Refines (input ▸ output ▸ v) := by
  subst c d
  exact ⟨same, space, costs⟩

/-- A successful owning replacement relates the two contract calls made
    by the elaborator, each using its own provider's published interface.
    The casts use only the input, output and arity checks in `check`. -/
theorem check_contract {f g : Function} {types other : List LinearType} {result}
    (checked : check f g types other = .ok result) :
    ∃ (arity : g.decl.params.length = f.decl.params.length)
      (input : g.input = f.input) (output : g.output = f.output), ∃ p q,
      f.interface (f.output.publicExits types) = .ok p ∧
      g.interface (g.output.publicExits other) = .ok q ∧
      ∀ {k : Nat} (args : Vector (Operand k) f.decl.params.length),
        (Elaborated.contract f p.val p.property args).Refines
          (input ▸ output ▸ Elaborated.contract g q.val q.property (arity.symm ▸ args)) := by
  dsimp only [check] at checked
  split at checked
  · obtain ⟨_, _, checked⟩ := bind_ok checked
    obtain ⟨p, hp, checked⟩ := bind_ok checked
    obtain ⟨q, hq, checked⟩ := bind_ok checked
    split at checked <;> try contradiction
    split at checked <;> try contradiction
    split at checked <;> try contradiction
    rename_i arity input output
    unfold provide at hp hq
    obtain ⟨⟨d, ok⟩, hd, ep⟩ := bind_ok hp
    obtain ⟨⟨e, ok'⟩, he, eq⟩ := bind_ok hq
    cases Except.ok.inj ep
    cases Except.ok.inj eq
    refine ⟨arity, input, output, _, _, hd, he, ?_⟩
    intro k args
    obtain ⟨r, t, pub, pub', fits, same, costs⟩ := align arity input output checked args
    obtain ⟨left, lreq, lb⟩ := contract_data f d ok pub args
    obtain ⟨right, rreq, rb⟩ := contract_data g e ok' pub' (arity.symm ▸ args)
    apply cast_refines
    · exact left.trans (same.trans right.symm)
    · rw [lreq, rreq]
      exact fits
    · exact lb.trans (costs.trans rb.symm)
  · contradiction

/-- In a resolved client, replace one contract call between any two
    unchanged blocks. The candidate's own interface is available and
    checking the original declaration again returns the same public cap. -/
theorem check_client {f g : Function} {types other : List LinearType} {result}
    (checked : check f g types other = .ok result)
    {p} (reference : f.interface (f.output.publicExits types) = .ok p)
    {names : List String} (args : Vector (Operand names.length) f.decl.params.length)
    (before : Elaborated names.length a f.input) (after : Elaborated names.length f.output b)
    {claim : Option Expr} {old}
    (ok : (before.pricedSeq ((Elaborated.contract f p.val p.property args).pricedSeq after)).checkProgress
      names claim = .ok old) :
    ∃ (arity : g.decl.params.length = f.decl.params.length)
      (input : g.input = f.input) (output : g.output = f.output), ∃ q,
      g.interface (g.output.publicExits other) = .ok q ∧
      let call : Elaborated names.length f.input f.output :=
        input ▸ output ▸ Elaborated.contract g q.val q.property (arity.symm ▸ args)
      ∃ new, (before.pricedSeq (call.pricedSeq after)).checkProgress names claim = .ok new ∧
        new.val = old.val := by
  obtain ⟨arity, input, output, _, q, left, right, calls⟩ := check_contract checked
  cases Except.ok.inj (left.symm.trans reference)
  refine ⟨arity, input, output, q, right, ?_⟩
  have client := (Elaborated.Refines.refl before).pricedSeq ((calls args).pricedSeq (.refl after))
  exact client.checkProgress ok

end Replacement
end V.Linear
