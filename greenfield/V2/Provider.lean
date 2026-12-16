import V2.Post.Compare
import V2.Offer
import V2.Project

/-! A published procedure bill covers every input with at most n logical
slots. It includes dispatch, the possibility of an initially full buffer
and the space needed for overlapping allocations. The client may also
inspect a tighter, size-specific estimate of the actual linked body. -/
namespace V2.Named
open Static Store

def Procedure.models (p : Procedure) (b : Bill) : Prop :=
  ∀ n (a : Value p.params) s, (layout p.params).measure.size a ≤ n →
    let r := (Prog.call p.body.code.code).run sem a s
    r.2.Fits (b.budget n) ∧
    (layout p.body.ys).measure.size r.1 ≤ (layout p.params).measure.size a + b.growth

theorem Signature.Implementation.billed {b : Signature} (f : b.Implementation)
    (n : Nat) (x : b.Input) (s : Nat) (size : (layout b.params).measure.size x ≤ n) :
    let r := f.code.run sem x s
    r.2.Fits (b.bill.budget n) ∧
    (layout b.results).measure.size r.1 ≤ (layout b.params).measure.size x + b.bill.growth := by
  have growth : (infer f.code).growth ≤ b.bill.growth := f.priced.1
  have grow := (f.shaped.sound x s n size).1
  let cap := n + b.bill.growth
  have paid := f.shaped.covered x s cap (Nat.add_le_add size growth)
  have estimate := paid.weaken ((offer_sound _ _).trans (f.priced.2 cap))
  have stock := (layout b.params).phi_le x
  refine ⟨?_, Nat.le_trans grow (Nat.add_le_add_left growth _)⟩
  simp only [Covered, Funded, Offer.atSize, Demand.ofGate, Demand.Le, Bill.allowance] at estimate
  simp only [Usage.Fits, Bill.budget, cap] at *
  omega

theorem Procedure.weaken {p : Procedure} {a b : Bill}
    (has : p.models a) (fits : a.covers b = true) : p.models b := by
  intro n v s size
  obtain ⟨⟨step,cell,frame⟩,grow⟩ := has n v s size
  obtain ⟨g,t,c,f⟩ := Bill.covers_sound fits n
  exact ⟨⟨Nat.le_trans step t, Nat.le_trans cell c, Nat.le_trans frame f⟩,
    Nat.le_trans grow (Nat.add_le_add_left g _)⟩

theorem Procedure.billed (p : Procedure) : p.models p.bill :=
  fun n a s size => by
    have paid := (p.implementation .original).billed n a s size
    simp only [Procedure.implementation, p.body.code.original] at paid
    exact paid

def Signature.accepts (b : Signature) (a : Procedure) : Bool :=
  decide (a.key = b.key ∧ a.params = b.params ∧ a.results = b.results) && a.bill.covers b.bill &&
    Fact.covers a.clauses b.clauses

def Procedure.replaces (a b : Procedure) : Bool := b.signature.accepts a

theorem Procedure.replaces_sound {a b : Procedure} (ok : a.replaces b = true) :
    a.key = b.key ∧ a.params = b.params ∧ a.results = b.results ∧ a.models b.bill ∧ a.obeys b.clauses := by
  simp only [replaces, Signature.accepts, signature, b.checked, Bool.and_eq_true] at ok
  obtain ⟨key,args,out⟩ := of_decide_eq_true ok.1.1
  exact ⟨key,args,out, Procedure.weaken a.billed ok.1.2,
    fun x s => Fact.covers_sound ok.2 (a.obeys_declared x s)⟩

def conforms (impl spec : List Procedure) : Bool :=
  spec.all fun b => impl.any fun a => a.replaces b

theorem conforms_sound {impl spec : List Procedure} (h : conforms impl spec = true) :
    ∀ b ∈ spec, ∃ a ∈ impl, a.key = b.key ∧ a.params = b.params ∧
      a.results = b.results ∧ a.models b.bill ∧ a.obeys b.clauses := by
  intro b member
  obtain ⟨a,inImpl,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp h b member)
  exact ⟨a, inImpl, Procedure.replaces_sound ok⟩

end V2.Named
