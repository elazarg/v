import V.LinearCountProof
import V.LinearLoanElaboration

namespace V.Linear.ReservationSemantics.Source
open Owned

/-- Locals extend the word frame for the entire suffix of this block.
    Evaluation uses the image at the binding, before any later edits. -/
def localValue (ns : List String) (e : Expr) (rest : Model (ns.length+1)) : Model ns.length :=
  Model.charge (fun xs i =>
    rest (extend (Scalar.word (Scalar.value ns xs i.data.size e)) xs) i) 0 (e.cost + 1)

/-- The linked array helper supplies the edit and its observed work.
    Compute the owner gate, dispatch, live capacity and refund here. -/
def edit (p : Borrow.Tail j false r) (args : Vector (Operand k) j) : Model k :=
  fun xs image _ gate => do
    if fits : image.data.size ≤ image.capacity then
      let values := args.map (Operand.read xs)
      let full := p.bound.eval image.data.size
      let limit := match p.wordBound with
        | none => full
        | some cap => min full (cap.val.eval image.data.size values)
      gate (1 + j + limit)
      let out := p.run ⟨image.data, image.capacity, fits⟩ values (by simp)
      return ⟨⟨out.after.data, image.capacity, none⟩, 1 + j + limit, limit - out.work,
        1 + j + out.work, 0, 1 + p.depth, 0⟩
    else throw "invalid buffer image"

def Fixed (arrays : Borrow.Table) (name : String) : Prop :=
  ∃ g, arrays.functions.find? (·.decl.name == name) = some g ∧ ∃ p, g.impl = .fixed p

inductive Loan (arrays : Borrow.Table) (ns : List String) (name : String) (args : List OwnArg) :
    Model ns.length → Prop where
  | fixed {g : Borrow.Function} {p : Borrow.Tail g.decl.params.length false g.decl.returnsWord}
      {pass : Vector (Operand ns.length) g.decl.params.length} :
      arrays.functions.find? (·.decl.name == name) = some g →
      g.impl = .fixed p →
      Elaborated.loanOperands ns name args g.decl.params.length = .ok pass →
      Loan arrays ns name args (edit p pass)

theorem Loan.unique {arrays : Borrow.Table} {ns : List String} {name : String}
    {args : List OwnArg} {m n : Model ns.length} (a : Loan arrays ns name args m)
    (b : Loan arrays ns name args n) : m = n := by
  cases a with
  | fixed found impl pass =>
    cases b with
    | fixed found' impl' pass' =>
      rw [found] at found'
      cases found'
      rw [impl] at impl'
      cases impl'
      rw [pass] at pass'
      cases pass'
      rfl

local instance : View Port.array.El := inferInstanceAs (View Buffer)

theorem edit_adequate (p : Borrow.Tail j false r) (args : Vector (Operand k) j)
    (price : Time k) (sound : ∀ n xs, p.quote n (args.map (Operand.read xs)) ≤ price.eval n xs) :
    Implements (Code.borrowFixed p args price sound : Code k Buffer Buffer) (edit p args) := by
  intro xs b space gate
  change Buffer at b
  change observe (A := Buffer) (B := Buffer) (Code.borrowFixed p args price sound) completed xs b space gate = edit p args xs (completed b) space gate
  have model : edit p args xs (completed b) space gate = (do
      let values := args.map (Operand.read xs)
      let limit := p.quote b.data.size values
      gate (1 + j + limit)
      let out := p.run b values (by simp)
      return ⟨⟨out.after.data, b.capacity, none⟩, 1 + j + limit, limit - out.work,
        1 + j + out.work, 0, 1 + p.depth, 0⟩) := by
    cases w : p.wordBound <;> simp only [edit, completed, b.fits, ↓reduceDIte, Borrow.Tail.quote, w]
    all_goals rfl
  rw [model]
  unfold observe
  cases pay : gate (1 + j + p.quote b.data.size (args.map (Operand.read xs))) with
  | error msg =>
    rw [Code.borrowFixed_denied p args price sound xs b space gate pay]
    simp only [pay]; rfl
  | ok u =>
    cases u
    obtain ⟨v,run,out,need,work,give,frames,peak,_,cap,_,extra⟩ :=
      Code.borrowFixed_receipt p args price sound xs b space gate pay
    rw [run]
    simp only [pay, Except.map, completed, cap, need, give, work, frames, peak, extra]
    rw [out]
    rfl

end V.Linear.ReservationSemantics.Source
