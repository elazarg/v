import V.Admission
import V.Loan.Program

/-!
# Keep mutually exclusive work on separate paths

When one branch exits a block, only its sibling can reach the remainder.
Move the remainder into that arm. The forward quote can now take the maximum
of the two path costs. No continuation is duplicated.
-/

namespace V.Loan

variable {len : Nat}

theorem valid : Prog.Valid (sem (len := len)) := by
  intro A B op a k
  cases op <;> simp [sem]

namespace Block

def exits : Block → Bool
  | .act (.ret _) | .act .stop | .act .next | .act (.move _) => true
  | .seq _ y => y.exits
  | .branch _ x y => x.exits && y.exits
  | _ => false

/-- A branch with two continuing arms stays shared. -/
def follow (p rest : Block) : Block :=
  match p with
  | .branch t x y =>
    if x.exits then .branch t x (.seq y rest)
    else if y.exits then .branch t (.seq x rest) y
    else .seq p rest
  | _ => .seq p rest

theorem follow_le (p rest : Block) (n : Nat) :
    (p.follow rest).bound.eval n ≤ (p.seq rest).bound.eval n := by
  cases p with
  | branch t x y =>
    simp only [follow]
    split <;> (try split) <;>
      simp only [bound, compute, Bound.eval_plus, Bound.eval_choice, Bound.eval] <;> omega
  | _ => exact Nat.le_refl _

private def resume (r : State len × Usage) (k : State len → Nat → State len × Usage)
    (space : Nat) : State len × Usage :=
  if r.1.flow = .active then Prog.thenRun r k space else r

private theorem noCells (k : Nat) : Demand.zero.remaining k = k := by
  unfold Demand.remaining Demand.zero
  simp

private theorem run_seq (x y : Block) (n : Nat) (s : State len) (k : Nat) :
    ((x.seq y).compile len n).run sem s k =
      resume ((x.compile len n).run sem s k) ((y.compile len n).run sem) k := by
  have h := Prog.run_valid valid (x.compile len n) s k
  simp only [compile, Prog.run, Prog.thenRun, sem, resume, beq_iff_eq,
    Usage.zero_seq]
  split
  · simp [show Usage.zero.cells = Demand.zero from rfl, noCells]
  · simp [h]

private def charge (cost : Nat) (r : State len × Usage) : State len × Usage :=
  (r.1, (Usage.tick cost).seq r.2)

private theorem charge_resume (cost : Nat) (r : State len × Usage)
    (y : State len → Nat → State len × Usage) (k : Nat) :
    resume (charge cost r) y k = charge cost (resume r y k) := by
  have cell : ((Usage.tick cost).seq r.2).cells = r.2.cells := Demand.zero_seq _
  simp only [resume, charge, Prog.thenRun, cell]
  split <;> simp [Usage.seq_assoc]

private theorem run_branch (t : Test) (x y : Block) (n : Nat) (s : State len) (k : Nat) :
    ((Block.branch t x y).compile len n).run sem s k =
      charge t.cost ((s.test t).elim
        (fun a => (x.compile len n).run sem a k) (fun a => (y.compile len n).run sem a k)) := by
  simp only [compile, Prog.run, Prog.thenRun, sem, charge]
  rw [show (Usage.tick t.cost).cells.remaining k = k from noCells k]

private theorem exits_sound (p : Block) (ex : p.exits = true) (n : Nat) (s : State len) (k : Nat) :
    ((p.compile len n).run sem s k).1.flow ≠ .active := by
  induction p generalizing s k with
  | act a => cases a <;> simp_all [exits, compile, Prog.run, sem, State.act]
  | seq x y _ ih =>
    rw [run_seq, resume]
    split
    · exact ih ex _ _
    · assumption
  | branch t x y ih ik =>
    simp only [exits, Bool.and_eq_true] at ex
    rw [run_branch]
    cases s.test t
    · exact ih ex.1 _ _
    · exact ik ex.2 _ _
  | _ => contradiction

/-- The quoted bound may tighten, but exact execution, including all
resource demands, is identical to ordinary sequencing. -/
theorem follow_run (p rest : Block) (n : Nat) (s : State len) (k : Nat) :
    ((p.follow rest).compile len n).run sem s k =
      ((p.seq rest).compile len n).run sem s k := by
  cases p with
  | branch t x y =>
    simp only [follow]
    split
    · rename_i h
      simp only [run_seq, run_branch, charge_resume]
      cases s.test t with
      | inl a =>
        simp only [Sum.elim_inl, resume]
        exact congrArg (charge t.cost) (ite_eq_right (exits_sound x h n a k)).symm
      | inr a => simp only [Sum.elim_inr]
    · split
      · rename_i h
        simp only [run_seq, run_branch, charge_resume]
        cases s.test t with
        | inl a => simp only [Sum.elim_inl]
        | inr a =>
          simp only [Sum.elim_inr, resume]
          exact congrArg (charge t.cost) (ite_eq_right (exits_sound y h n a k)).symm
      · rfl
  | _ => rfl

end Block
end V.Loan
