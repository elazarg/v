import V2.AmortizedPrice

/-!
# Amortized admission for the core

The potential on an intermediate owner appears on opposite sides of two
successive inequalities. This pays for the full next gate before that
operation has returned any credits. The argument works for both steps and
cells, including operations that release more resources than they request.
-/
namespace V2.Static
open Store

namespace Funded
variable {before middle after : Nat} {x y u v : Demand}

theorem seq (first : Funded before middle x u) (second : Funded middle after y v) :
    Funded before after (x.seq y) (u.seq v) := by
  simp only [Funded, Demand.seq] at *
  omega

theorem refl (n : Nat) (u : Demand) : Funded n n u u := by
  unfold Funded
  omega

theorem weaken (h : Funded before after x u) (le : u.Le v) : Funded before after x v := by
  simp only [Funded, Demand.Le] at *
  omega

end Funded

variable {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}

namespace Covered
variable {a : α} {r : β × Usage} {t : γ × Usage} {u v : Usage}

theorem seq (left : Covered i j a r u) (right : Covered j k r.1 t v) :
    Covered i k a (t.1, r.2.seq t.2) (u.seq v) :=
  ⟨left.1.seq right.1, left.2.1.seq right.2.1, Demand.seq_mono left.2.2 right.2.2⟩

theorem weaken (h : Covered i j a r u) (le : u.Le v) : Covered i j a r v :=
  ⟨h.1.weaken le.1, h.2.1.weaken le.2.1, h.2.2.trans le.2.2⟩

theorem invoke (h : Covered i j a r u) : Covered i j a (r.1, r.2.invoke) u.invoke :=
  ⟨(Funded.refl _ _).seq h.1, h.2.1, Nat.add_le_add_left h.2.2.1 1, h.2.2.2⟩

/-- The sibling keeps its own potential and logical length. -/
theorem first (h : Covered i j a r u) (k : Account γ) (b : γ) :
    Covered (pair i k) (pair j k) (a,b) ((r.1,b),r.2) u := by
  simp only [Covered, pair, Funded] at *
  exact ⟨by omega, by omega, h.2.2⟩

end Covered

theorem Shape.covered {p : Prog Op α β} (h : Shape i j p) (a : α) (s n : Nat)
    (room : i.size a + (infer p).growth ≤ n) :
    Covered i j a (p.run sem a s) (p.quote (price n)) := by
  induction h generalizing s with
  | skip | tick | unit | ununit | inl | inr => exact ⟨.refl .., .refl .., .refl _⟩
  | assoc =>
    obtain ⟨⟨a,b⟩,c⟩ := a
    simp only [Prog.run, Prog.quote, Covered, pair, Nat.add_assoc]
    exact ⟨.refl .., .refl .., .refl _⟩
  | swap =>
    simp only [Prog.run, Prog.quote, Covered, pair, Nat.add_comm]
    exact ⟨.refl .., .refl .., .refl _⟩
  | dist =>
    obtain ⟨b,c⟩ := a
    cases b <;> exact ⟨.refl .., .refl .., .refl _⟩
  | prim op => exact price_sound op a s n (by omega)
  | @seq _ _ _ x y _ _ _ fst _ ih ik =>
    simp only [infer] at room
    have grow := (fst.sound a s n (by omega)).1
    exact (ih a s (by omega)).seq (ik (x.run sem a s).1 ((x.run sem a s).2.cells.remaining s)
      (by omega))
  | first _ ih =>
    simp only [pair, infer] at room
    exact (ih a.1 s (by omega)).first _ a.2
  | branch _ _ ih ik =>
    cases a with
    | inl x =>
      simp only [infer, sum, Sum.elim_inl] at room
      exact (ih x s (by omega)).weaken (Usage.le_join_left ..)
    | inr y =>
      simp only [infer, sum, Sum.elim_inr] at room
      exact (ik y s (by omega)).weaken (Usage.le_join_right ..)
  | @loop _ body visits _ per ih =>
    simp only [Prog.run, Prog.quote, infer] at *
    induction visits generalizing a s with
    | zero => exact ⟨.refl .., .refl .., .refl _⟩
    | succ count more =>
      rw [Nat.succ_mul] at room
      have grow := (per.sound a s n (by omega)).1
      exact (ih a s (by omega)).seq (more (body.run sem a s).1
        ((body.run sem a s).2.cells.remaining s) (by omega))
  | call _ ih => exact (ih a s room).invoke

/-- The global logical size ceiling is used only by length-dependent
edits. Every push and reservation retains its constant amortized price. -/
def Block.amortized (p : Block unitSize unitSize) : Usage :=
  p.code.quote (price (infer p.code).growth)

theorem Block.amortized_sound (p : Block unitSize unitSize) (s : Nat) :
    (p.code.run sem () s).2.Le p.amortized := by
  simpa [Covered, unitSize, Funded, Usage.Le, Demand.Le, amortized] using
    p.shape.covered () s (infer p.code).growth (by simp [unitSize])

end V2.Static
