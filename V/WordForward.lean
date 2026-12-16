import V.WordLowering
import V.WordAffine

namespace V.WordSource.Forward

open Symbolic (Check spend)
variable {k j : Nat}
local instance : NeZero radix := ⟨by decide⟩

abbrev Env (k j : Nat) := Vector (WordTerm k) j

def read (xs : Vector Word k) (r : Env k j) := r.map (WordTerm.eval xs)

-- The environment is a persistent vector. Substitution visits just the
-- new expression. Each use of a slot points to the existing immutable term.
-- Check the expansion before recursive comparison, rendering or evaluation.
private def bounded (t : WordTerm k) : Check Unit := do
  discard <| liftM (m := Except String) ((Symbolic.inspect t).run 4096)

private def reduce (t : WordTerm k) : WordTerm k :=
  match t with
  | .bin .add .. | .bin .sub .. | .bin .mul .. =>
    match (Symbolic.inspect t).run 32 with
    | .ok (_, left) =>
      let short := t.collect
      if ((Symbolic.inspect short).run (31 - left)).isOk then short else t
    | .error _ => t
  | _ => t

private theorem eval_reduce (xs : Vector Word k) (t : WordTerm k) :
    (reduce t).eval xs = t.eval xs := by
  unfold reduce
  split <;> first | rfl | (split <;> first | rfl | (dsimp only; split <;> simp [WordTerm.eval_collect]))

private def expression (ns : List String) (r : Env k ns.length) (e : Expr) :
    Check { t : WordTerm k // ∀ xs,
      (eval ns (read xs r) e).map Prod.fst = some (t.eval xs) } :=
  match h : WordCore.expression ns e with
  | .error msg => throw msg
  | .ok v => do
    let t ← v.explain
    let applied := t.val.subst r
    bounded applied
    let result := reduce applied.normalize
    bounded result
    return ⟨result, fun xs => by
      rw [(adequate ns h).2, Option.map_some]
      simp only [result, eval_reduce, WordTerm.eval_normalize, applied, WordTerm.eval_subst,
        t.property, read]⟩

/-- A block may leave immediately or reach its caller's continuation.
    The exit value is a result word in a function, a next/break bit in a
    visit. The caller always receives the latest versions of the slots. -/
structure Flow (k j : Nat) where
  regs : Env k j
  left : WordTerm k := .lit 0
  value : WordTerm k := .lit 0

def truthy (x : Word) : Bool := x.val != 0

def Flow.resume (q : Flow k j) (xs : Vector Word k) (done : Vector Word j → Word → α)
    (tail : Vector Word j → Option α) : Option α :=
  if truthy (q.left.eval xs) then some (done (read xs q.regs) (q.value.eval xs))
  else tail (read xs q.regs)

private def merge (t : WordTerm k) (a b : Flow k j) : Flow k j :=
  ⟨Vector.ofFn fun i : Fin j => WordTerm.mux t a.regs[i] b.regs[i],
    .mux t a.left b.left, .mux t a.value b.value⟩

private def validate (q : Flow k j) : Check Unit := do
  for v in q.regs.toArray do spend; bounded v
  bounded q.left
  bounded q.value

private theorem resume_merge (t : WordTerm k) (a b : Flow k j) (xs : Vector Word k)
    (done : Vector Word j → Word → α) (tail : Vector Word j → Option α) :
    (merge t a b).resume xs done tail =
      if truthy (t.eval xs) then a.resume xs done tail else b.resume xs done tail := by
  have eq : read xs (merge t a b).regs =
      if truthy (t.eval xs) then read xs a.regs else read xs b.regs := by
    split <;> rename_i ht <;> ext <;> simp_all [truthy, read, merge, WordTerm.eval_mux, Word.select]
  simp only [Flow.resume, eq]
  simp only [merge, WordTerm.eval_mux, Word.select, truthy]
  by_cases ht : (t.eval xs).val != 0 <;> simp [ht]

/-- Re-entering the same branch can use the value known on that edge.
    An assignment to a guard slot changes its term and invalidates the test. -/
private def edge (t : WordTerm k) (take : Bool) (r : Env k j) : Env k j :=
  r.map (WordTerm.onEdge t take)

private theorem read_edge (r : Env k j) (t : WordTerm k) (xs : Vector Word k)
    (take : Bool) (h : truthy (t.eval xs) = take) : read xs (edge t take r) = read xs r := by
  subst take
  ext i hi
  simp only [read, edge, Vector.getElem_map, truthy, WordTerm.eval_onEdge]

private abbrev Exec (j : Nat) (α : Type) := Run (Vector Word j) α

private abbrev Proof (r : Env k j) (done : Vector Word j → Word → α)
    (p : Exec j α → Exec j α) :=
  { q : Flow k j // ∀ xs tail, (p tail (read xs r)).map Prod.fst =
      q.resume xs done (fun ys => (tail ys).map Prod.fst) }

private def append {r : Env k j} {done : Vector Word j → Word → α}
    {p u : Exec j α → Exec j α} (a : Proof r done p) (b : Proof a.val.regs done u) :
    Check (Proof r done (fun tail => p (u tail))) := do
  let z := merge a.val.left a.val b.val
  validate z
  return ⟨z, fun xs tail => by
    rw [a.property, resume_merge]
    unfold Flow.resume
    split
    · simp_all
    · exact b.property xs tail⟩

private def fork {r : Env k j} {done : Vector Word j → Word → α}
    {p u : Exec j α → Exec j α} {test : Exec j Bool} (t : WordTerm k)
    (ok : ∀ xs, (test (read xs r)).map Prod.fst = some (truthy (t.eval xs)))
    (a : Proof (edge t true r) done p) (b : Proof (edge t false r) done u) :
    Check (Proof r done (fun tail => choose test (p tail) (u tail))) := do
  let z := merge t a.val b.val
  validate z
  return ⟨z, fun xs tail => by
    have h := ok xs
    simp only [choose]
    rw [resume_merge]
    cases he : test (read xs r) with
    | none => simp [he] at h
    | some pair =>
      obtain ⟨v,n⟩ := pair
      simp only [he, Option.map_some, Option.some.injEq] at h
      subst v
      cases ht : truthy (t.eval xs)
      · have hb := b.property xs tail
        rw [read_edge _ _ _ _ ht] at hb
        simp only [bind, Option.bind, Bool.false_eq_true, ↓reduceIte, pure]
        cases hx : u tail (read xs r) <;> rw [hx] at hb <;> exact hb
      · have ha := a.property xs tail
        rw [read_edge _ _ _ _ ht] at ha
        simp only [bind, Option.bind, ↓reduceIte, pure]
        cases hx : p tail (read xs r) <;> rw [hx] at ha <;> exact ha⟩

private def storeWord (ns : List String) (r : Env k ns.length) (name : String) (e : Expr) :
    Check {r' : Env k ns.length // ∀ xs,
      (store ns name e (read xs r)).map Prod.fst = some (read xs r')} := do
  if hi : ns.idxOf name < ns.length then
    let w ← expression ns r e
    return ⟨r.set _ w.val hi, fun xs => by
      have h := w.property xs
      simp only [store, read, Vector.map_set, dite_eq_left hi] at h ⊢
      cases hx : eval ns (r.map (WordTerm.eval xs)) e <;> simp_all⟩
  else throw s!"unknown word '{name}'"

private theorem followed_val {a : Run β γ} {x : β} {y : γ}
    (h : (a x).map Prod.fst = some y) (b : Run γ α) :
    (followed a b x).map Prod.fst = (b y).map Prod.fst := by
  unfold followed
  cases hx : a x with
  | none => simp [hx] at h
  | some pair =>
    obtain ⟨z,n⟩ := pair
    simp only [hx, Option.map_some, Option.some.injEq] at h
    subst z
    simp only [bind, Option.bind]
    cases b y <;> rfl

private theorem test_val (ns : List String) (r : Env k ns.length) (e : Expr)
    (t : WordTerm k) (h : ∀ xs, (eval ns (read xs r) e).map Prod.fst = some (t.eval xs))
    (xs : Vector Word k) :
    (truth ns e (read xs r)).map Prod.fst = some (truthy (t.eval xs)) := by
  have ht := h xs
  rw [truth]
  cases he : eval ns (read xs r) e <;> simp_all [truthy]

private def jump (r : Vector Word j) (w : Word) := (r, truthy w)

private def more (q : Flow k j) := WordTerm.mux q.left q.value (.lit 1)

private theorem pass_val {ns : List String} {body : RepeatStmt} {r : Env k ns.length}
    (a : Proof r jump (fun tail => visit ns tail body)) (xs : Vector Word k) :
    (visit ns (leave ns true) body (read xs r)).map Prod.fst =
      some (read xs a.val.regs, truthy ((more a.val).eval xs)) := by
  rw [a.property xs (leave ns true)]
  simp only [Flow.resume, jump, more, WordTerm.eval_mux, Word.select, truthy]
  split <;> simp_all [leave, WordTerm.eval]; decide

private theorem iterate_val {b : Run α (α × Bool)} {x y : α} {go : Bool}
    (ok : (b x).map Prod.fst = some (y, go)) (n paid : Nat) :
    (iterate b (n+1) paid x).map Prod.fst =
      if go then (iterate b n 0 y).map Prod.fst else some y := by
  have cost (s : α) (i : Nat) (m : Nat) :
      (iterate b i m s).map Prod.fst = (iterate b i 0 s).map Prod.fst := by
    suffices ∀ p, (iterate b i m s).map Prod.fst = (iterate b i p s).map Prod.fst from this _
    induction i generalizing s m with
    | zero => intro; rfl
    | succ i ih =>
      intro p
      rw [iterate, iterate]
      cases b s <;> simp only [bind, Option.bind] <;> first | rfl | (split <;> first | rfl | apply ih)
  rw [iterate]
  cases h : b x with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨⟨r,f⟩,n⟩ := pair
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    cases f <;> first | rfl | exact cost _ _ _

private abbrev LoopResult (r : Env k j) (b : Run (Vector Word j) (Vector Word j × Bool)) (n : Nat) :=
  { z : Env k j // ∀ xs, (iterate b n 2 (read xs r)).map Prod.fst = some (read xs z) }

/-- The active flag masks later writes on paths that already broke.
    The invariant is updated before the recursive call, so the fuel check
    can stop a huge literal repeat without building a continuation stack. -/
private def loop {ns : List String} {body : RepeatStmt}
    (step : ∀ r : Env k ns.length, Check (Proof r jump (fun tail => visit ns tail body)))
    (r : Env k ns.length) (limit : Nat) :
    Check (LoopResult r (visit ns (leave ns true) body) limit) :=
  go limit 2 r (.lit 1) (fun _ => rfl)
where
  go (n paid : Nat) (regs : Env k ns.length) (active : WordTerm k)
      (inv : ∀ xs, (iterate (visit ns (leave ns true) body) limit 2 (read xs r)).map Prod.fst =
        if truthy (active.eval xs) then
          (iterate (visit ns (leave ns true) body) n paid (read xs regs)).map Prod.fst
        else some (read xs regs)) :
      Check (LoopResult r (visit ns (leave ns true) body) limit) := do
    match n, inv with
    | 0, inv => return ⟨regs, fun xs => by rw [inv]; split <;> rfl⟩
    | n+1, inv =>
      spend
      if h : active = .lit 0 then
        return ⟨regs, fun xs => by rw [inv, h]; rfl⟩
      let a ← step regs
      let next := merge active {a.val with value := more a.val} {regs}
      validate next
      go n 0 next.regs next.value (fun xs => by
        rw [inv, iterate_val (pass_val a xs)]
        have eq : read xs next.regs =
            if truthy (active.eval xs) then read xs a.val.regs else read xs regs := by
          split <;> rename_i ht <;> ext <;>
            simp_all [next, merge, read, truthy, WordTerm.eval_mux, Word.select]
        rw [eq]
        simp only [next, merge, WordTerm.eval_mux, Word.select, truthy]
        by_cases h : (active.eval xs).val != 0 <;> simp [h, WordTerm.eval])

private def pass (ns : List String) (r : Env k ns.length) (body : RepeatStmt) :
    Check (Proof r jump (fun tail => visit ns tail body)) :=
  match body with
  | .done => return ⟨{regs := r}, fun _ _ => rfl⟩
  | .next _ => return ⟨⟨r, .lit 1, .lit 1⟩, fun _ _ => rfl⟩
  | .stop => return ⟨⟨r, .lit 1, .lit 0⟩, fun _ _ => rfl⟩
  | .step (.set name e) rest => do
    let v ← storeWord ns r name e
    let q ← pass ns v.val rest
    return ⟨q.val, fun xs tail => (followed_val (v.property xs) _).trans (q.property xs tail)⟩
  | .nested (.fixed n) inner rest => do
    let v ← loop (body := inner) (fun r => pass ns r inner) r n
    let q ← pass ns v.val rest
    return ⟨q.val, fun xs tail => (followed_val (v.property xs) _).trans (q.property xs tail)⟩
  | .branch e y n rest => do
    let t ← expression ns r e
    let a ← pass ns (edge t.val true r) y
    let b ← pass ns (edge t.val false r) n
    let arms ← fork t.val (test_val ns r e t.val t.property) a b
    let suffix ← pass ns arms.val.regs rest
    append arms suffix
  | _ => throw "unsupported word visit"

private def result (_ : Vector Word j) (v : Word) := v

private def ret (ns : List String) (r : Env k ns.length) (e : Option Expr) :
    Check (Proof r result (fun _ => returnWord ns e)) :=
  match e with
  | none => throw "missing word result"
  | some e => do
    let w ← expression ns r e
    return ⟨⟨r, .lit 1, w.val⟩, fun xs tail => by
      have h := w.property xs
      simp only [returnWord, bind, Option.bind]
      cases hx : eval ns (read xs r) e <;> simp [hx] at h
      simp only [Flow.resume, result, ← h]
      rfl⟩

private def immediateTest (ns : List String) (r : Env k ns.length) (name : String) (n : Nat) :
    Check {t : WordTerm k // ∀ xs, (immediate ns name n (read xs r)).map Prod.fst =
      some (truthy (t.eval xs))} := do
  if hi : ns.idxOf name < ns.length then
    if hn : n < radix then
      return ⟨.flag .eq r[ns.idxOf name] (.lit ⟨n, hn⟩), fun xs => by
        simp [immediate, getElem?_pos, hi, read, WordTerm.eval_flag, WordTerm.eval,
          Cmp.evalWord, Cmp.test, truthy]
        split <;> simp_all⟩
    else throw "word literal out of range"
  else throw s!"unknown word '{name}'"

private def statements (ns : List String) (r : Env k ns.length) (body : List ArrayStmt) :
    Check (Proof r result (fun tail => block ns tail body)) :=
  match body with
  | [] => return ⟨{regs := r}, fun xs tail => by dsimp only; rw [block]; rfl⟩
  | .ret e :: _ => do
    let q ← ret ns r e
    return ⟨q.val, fun xs tail => by dsimp only; rw [block]; exact q.property xs tail⟩
  | .guardEq name n e :: rest => do
    let t ← immediateTest ns r name n
    let y ← ret ns (edge t.val true r) e
    let b ← statements ns (edge t.val false r) rest
    let q ← fork t.val t.property y b
    return ⟨q.val, fun xs tail => by dsimp only; rw [block]; exact q.property xs tail⟩
  | .branch e y n :: rest => do
    let t ← expression ns r e
    let a ← statements ns (edge t.val true r) y
    let b ← statements ns (edge t.val false r) n
    let arms ← fork t.val (test_val ns r e t.val t.property) a b
    let suffix ← statements ns arms.val.regs rest
    let q ← append arms suffix
    return ⟨q.val, fun xs tail => by dsimp only; rw [block]; exact q.property xs tail⟩
  | .set name e :: rest => do
    let v ← storeWord ns r name e
    let q ← statements ns v.val rest
    return ⟨q.val, fun xs tail => by dsimp only; rw [block, followed_val (v.property xs)]; exact q.property xs tail⟩
  | .bounded (.fixed n) body :: rest => do
    let v ← loop (body := body) (fun r => pass ns r body) r n
    let q ← statements ns v.val rest
    return ⟨q.val, fun xs tail => by
      dsimp only; rw [block, repeatBody, followed_val (v.property xs)]
      exact q.property xs tail⟩
  | _ => throw "unsupported word statement"
termination_by sizeOf body
decreasing_by all_goals simp_wf; omega

private def execute (stmts : List ArrayStmt) (ns : List String) (r : Env k ns.length)
    (locals : List (String × Expr)) :
    Check { t : WordTerm k // ∀ xs w ticks, program stmts ns locals (read xs r) = some (w, ticks) →
      t.eval xs = w } :=
  match locals with
  | [] => do
    let q ← statements ns r stmts
    return ⟨q.val.value, fun xs w ticks h => by
      rw [program] at h
      have he := q.property xs (fun _ => none)
      dsimp only at he; rw [h] at he
      simp only [Option.map_some, Flow.resume, result] at he
      split at he
      · exact (Option.some.inj he).symm
      · contradiction⟩
  | (name, e) :: rest => do
    let v ← expression ns r e
    let next := (r.push v.val).cast (show ns.length + 1 = (ns ++ [name]).length by simp)
    let t ← execute stmts (ns ++ [name]) next rest
    return ⟨t.val, fun xs w ticks h => by
      have val := v.property xs
      simp only [program, followed, localValue, bind, Option.bind] at h
      cases he : eval ns (read xs r) e <;> rw [he] at h val
      · contradiction
      simp only [Option.map_some, Option.some.injEq] at val
      simp only [pure] at h
      unfold next at t
      simp only [read] at h
      split at h
      · contradiction
      · rename_i pair hpair
        cases h
        apply t.property xs _ pair.snd
        simp only [read, Symbolic.map_cast, Vector.map_push, ← val]
        exact hpair⟩

def explain (names : List String) (locals : List (String × Expr)) (stmts : List ArrayStmt)
    (v : WordCore.Result names.length) (ok : WordCore.lower names locals stmts = .ok v) :
    Symbolic.Explain fun xs => (v.code.run xs).val := do
  let t ← execute stmts names (Symbolic.vars _) locals
  return ⟨t.val, fun xs => t.property xs _ (v.code.run xs).spent (by
    rw [read, Symbolic.eval_vars]
    exact lower_adequate ok xs)⟩

end V.WordSource.Forward
