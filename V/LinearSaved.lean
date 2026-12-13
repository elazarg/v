import V.LinearBind
import V.LinearPair

namespace V.Linear.Code
open Owned

variable {k : Nat} {a b : Port}

/-- Read the operand and initialize the storage. Leave a third credit
    attached to the word for its eventual consumption. -/
private def saveEffect : Effect k where
  grant := .single (.const 3)
  debit := .const 3
  peak := .single (.const 1)
  growth := .const 1

def save (op : Operand k) : Body k a (.pair .cell a) :=
  ⟨.one prependUnmarked saveEffect, fun xs x space gate => do
    gate 3
    if h : 1 ≤ space then
      let out : (Port.pair .cell a).El := (⟨op.read xs⟩, x)
      have co : cells (α := (Port.pair .cell a).El) out = 1 + cells x := rfl
      let r : Receipt x (Port.pair .cell a).El space :=
        ⟨out, 3, 0, 2, 1, 0, by change held x + 3 = 1 + held x + 2 + 0; omega,
          by omega, h, 0, Nat.zero_le _⟩
      have rel : prependUnmarked.Rel (tags x) (tags r.out) :=
        fun fit => ⟨_, rfl, .pair .hole fit, Nat.le_of_eq (Nat.zero_add _)⟩
      return ⟨r, _, _, List.mem_cons_self, rel,
        by simp [Effect.Covers, r, saveEffect, co] <;> omega,
        by simp [Facts.Holds, saveEffect]⟩
    else throw "save requires one free cell"⟩

/- The continuation can spend the released cell immediately. Subtract
   only from constant terms, keeping every bound nonnegative. -/
private def reuse (f : Form k) : Form k := { f with base := f.base - 1 }

private theorem reuse_bound (f : Form k) (c : Nat) (xs : Vector Word k) :
    f.eval c xs ≤ 1 + (reuse f).eval c xs := by
  simp only [Form.eval, reuse, Form.dot]
  omega

private def reuseTime (t : Time k) : Time k := { t with linear := reuse t.linear }

private def reusePeak (u : Upper k) : Upper k := ⟨reuseTime u.head, u.tail.map reuseTime⟩

private theorem reusePeak_bound (u : Upper k) (c : Nat) (xs : Vector Word k) :
    u.eval c xs ≤ 1 + (reusePeak u).eval c xs := by
  let peak := fun (fs : List (Time k)) => fs.foldr (fun f n => max (f.eval c xs) n) 0
  change peak (u.head :: u.tail) ≤ 1 + peak ((u.head :: u.tail).map reuseTime)
  induction u.head :: u.tail with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    change max (t.eval c xs) (peak ts) ≤ 1 + max ((reuseTime t).eval c xs) (peak (ts.map reuseTime))
    have term : t.eval c xs ≤ 1 + (reuseTime t).eval c xs := by
      have := reuse_bound t.linear c xs
      simp only [Time.eval, reuseTime]
      omega
    omega

private def afterTake (e : Effect k) : Effect k :=
  { e with growth := reuse e.growth, peak := reusePeak e.peak, facts := wordFacts e.facts }

private def takeFlow (flow : Flow k) : Flow k :=
  ⟨flow.edges.filterMap fun (p,e) => (keepSecond.seq p).map fun path => (path, afterTake e)⟩

private def releaseOne (body : Body k a b) : Body k (.pair .cell a) b :=
  ⟨takeFlow body.flow, fun xs input space gate => do
    let ⟨r, h⟩ ← body.run xs input.2 (space + 1) gate
    return by
      have hi : held input = 1 + held input.2 := rfl
      have ci : cells input = 1 + cells input.2 := rfl
      refine ⟨⟨r.out, r.need, r.give, 1 + r.work, r.peak - 1, r.frames,
        ?_, ?_, ?_, r.extra, ?_⟩, ?_⟩
      · have := r.balance; omega
      · have := r.fits; omega
      · have := r.capacity; omega
      · have := r.bounded; omega
      obtain ⟨p, e, mem, rel, bound, facts⟩ := h
      have pre : keepSecond.Rel (tags input) (tags input.2) :=
        fun fit => ⟨_, rfl, fit.side true, Tags.kept_side_le _ _ true fit⟩
      obtain ⟨q, hq, rq⟩ := pre.seq rel
      refine ⟨q, afterTake e, List.mem_filterMap.mpr ⟨(p,e), mem, by simp [hq]⟩,
        rq, ?_, wordFacts_hold facts⟩
      have cap : cells input.2 - 1 ≤ cells input - 1 := by omega
      have := e.grant.mono xs cap
      have := e.debit.mono xs cap
      have := e.peak.mono xs cap
      have := e.growth.mono xs cap
      have := reuse_bound e.growth (cells input - 1) xs
      have := reusePeak_bound e.peak (cells input - 1) xs
      simp only [Effect.Covers, afterTake] at bound ⊢
      omega⟩

/-- The stored credit funds the read. Only the continuation needs a grant. -/
def takeWord (body : Body (k+1) a b) : Body k (.pair .cell a) b :=
  bindWord (fun _ p => p.1.value) wordLimit (fun xs p => withinLimit p.1.value xs) 0
    (releaseOne body)

end V.Linear.Code
