import V.LinearTogether

namespace V.Linear.Code
open Owned

variable {k : Nat} {a b c d : Port}

private def resize {args : Vector Word k} {flow : Flow k} {y : b.El} {s t : Nat}
    (h : s = t) (v : {r : Receipt y d.El s // flow.Covers args r}) :
    {r : Receipt y d.El t // flow.Covers args r} :=
  ⟨⟨v.val.out, v.val.need, v.val.give, v.val.work, v.val.peak, v.val.frames,
    v.val.balance, v.val.fits, h ▸ v.val.capacity, v.val.extra, v.val.bounded⟩, by subst t; exact v.property⟩

private theorem run_resize (g : Body k b d) (args : Vector Word k) (y : b.El)
    (gate : Nat → Except String Unit) {s t : Nat} (h : s = t) :
    g.run args y t gate = (g.run args y s gate).map (resize h) := by
  subst t
  cases g.run args y s gate <;> rfl

private theorem receipt_eq {x : a.El} {s : Nat} {r t : Receipt x b.El s}
    (out : r.out = t.out) (need : r.need = t.need) (give : r.give = t.give)
    (work : r.work = t.work) (peak : r.peak = t.peak) (frames : r.frames = t.frames)
    (extra : r.extra = t.extra) :
    r = t := by
  cases r; cases t
  exact Receipt.mk.injEq .. |>.mpr ⟨out, need, give, work, peak, frames, extra⟩

/-- The split estimate changes neither the receipt nor the first failed gate. -/
theorem run_paired (f : Body k a c) (g : Body k b d) (args : Vector Word k)
    (pair : (Port.pair a b).El) (s : Nat) (gate : Nat → Except String Unit) :
    ((paired f g).run args pair s gate).map Subtype.val =
    (((first (c := b) f).seq (second (c := c) g)).run args pair s gate).map Subtype.val := by
  cases hu : f.run args pair.1 s gate with
  | error e => simp only [paired, first, WithResult.discard, WithResult.first, WithResult.ofBody, seq, hu]; rfl
  | ok u =>
    simp only [paired, first, second, WithResult.discard, WithResult.first, WithResult.second,
      WithResult.ofBody, seq, runNext, hu, bind, pure, Except.bind, Except.pure, Except.map]
    let after := fun n => gate (u.val.credit.request n)
    have space : cells pair.1 + s - cells u.val.out =
        cells pair + s - cells (α := (Port.pair c b).El) (u.val.out, pair.2) := by
      change _ = cells pair.1 + cells pair.2 + s - (cells u.val.out + cells pair.2)
      omega
    erw [run_resize g args pair.2 after space]
    cases hv : g.run args pair.2 (cells pair.1 + s - cells u.val.out) after with
    | error e => rfl
    | ok v =>
      apply congrArg Except.ok
      apply receipt_eq <;> try rfl
      change max u.val.peak (cells u.val.out + v.val.peak - cells pair.1) =
        max u.val.peak (cells u.val.out + cells pair.2 + v.val.peak - (cells pair.1 + cells pair.2))
      omega

theorem run_together (f : Body k a c) (g : Body k b d) (args : Vector Word k)
    (pair : (Port.pair a b).El) (s : Nat) (gate : Nat → Except String Unit) :
    ((together f g).run args pair s gate).map Subtype.val =
    (((first (c := b) f).seq (second (c := c) g)).run args pair s gate).map Subtype.val := by
  let observe (h : Body k (.pair a b) (.pair c d)) := (h.run args pair s gate).map Subtype.val
  change observe (together f g) = _
  simp only [together]
  split
  · exact run_paired f g args pair s gate
  · rfl

end V.Linear.Code
