import V.VisitRefinement

namespace V.Borrow.StrideEdit
open Indexed

/-- In each pair the second word is a pending count. The original
    visit reads and clears it. The extracted visit delegates both edits. -/
def clearAt : ArrayFn where
  name := "clearAt"
  array := "meters"
  params := ["pos"]
  budget := none
  returnsWord := true
  locals := [("count", .lit 0)]
  body := [.atIndex "i" "meters" (.var "pos")
    (.step (.load "meters" (.var "i") "count")
      (.step (.store "meters" (.var "i") (.lit 0)) .done)) .done,
    .ret (some (.var "count"))]

private def index : Expr := .bin .add (.var "pos") (.lit 1)

def visit (extracted : Bool) : RepeatStmt :=
  let rest : RepeatStmt :=
    .step (.set "total" (.bin .add (.var "total") (.var "count")))
      (.step (.set "pos" (.bin .add (.var "pos") (.lit 2))) .done)
  let hit : RepeatStmt :=
    if extracted then .step (.call "clearAt" "meters" [index] (some "count")) rest
    else .step (.load "meters" (.var "slot") "count")
      (.step (.store "meters" (.var "slot") (.lit 0)) rest)
  .branch (.compare .gt (.var "pos") (.lit 4294967293)) .stop .done
    (.probe "slot" (index, "meters") hit .stop (.next ()))

def collectCounts (extracted : Bool) : ArrayFn where
  name := "collectCounts"
  array := "meters"
  params := ["pos"]
  budget := none
  returnsWord := true
  locals := [("total", .lit 0), ("count", .lit 0)]
  body := [.bounded (.amortized (.length "meters") "pos" 2) (visit extracted),
           .ret (some (.var "total"))]

def source (extracted : Bool) : Pool where
  steps := 0
  slots := 0
  cells := 0
  frames := 0
  functions := (if extracted then [clearAt] else []) ++ [collectCounts extracted]
  body := []

private def helpers : Table :=
  (link {source true with functions := [clearAt]}).toOption.get (by rfl)

private def scope := {collectCounts true with params := ["pos", "total", "count"]}

private def compiled (extracted : Bool) : Progress (0 : Fin 3) 2 [] :=
  (compileProgress helpers scope (0 : Fin 3) 2 (visit extracted)).toOption.get (by cases extracted <;> rfl)

private def child : Tail.FixedCall 3 :=
  (compileFixedCall helpers scope "clearAt" "meters" [index] (some "count")).toOption.get (by rfl)

private def one : Word := ⟨1, by decide⟩
private def offset (xs : Vector Word 3) := Bin.add.evalWord xs[0] one

/-- The caller's slots are position, running total and latest count.
    Only the last of these receives the helper's result. -/
private def finish : Path bounded 3 [.destination] Nat :=
  .step (.assign 1 fun xs => .full (Bin.add.evalWord xs[1] xs[2]) 3)
    (.step (.assign 0 fun xs => .full (Bin.add.evalWord xs[0] ⟨2, by decide⟩) 3)
      (.advance fun _ => ()))

private def hit (extracted : Bool) : Path bounded 3 [.destination] Nat :=
  let loc : Location (Scope bounded [.destination]) := ⟨1, fun ctx => ctx.bindings 0⟩
  if extracted then .constantCall child 16 (fun _ => Nat.le_refl 16) finish
  else .step (.load loc 2) (.step (.store loc fun _ => .full ⟨0, by decide⟩ 1) finish)

private def path (extracted : Bool) : Path bounded 3 [] Nat :=
  .branch (fun xs => .full (Cmp.gt.evalWord xs[0] ⟨4294967293, by decide⟩) 3) .stop
    (.probe (d := .destination) ⟨3, fun {n} _ xs => .full (probeWord n (offset xs)) 3⟩
      (hit extracted) .stop)

/-- Check the descriptions above against both outputs of the visit compiler. -/
private theorem path_eq (extracted : Bool) : (compiled extracted).path = path extracted := by
  cases extracted <;> rfl

/-- Expand the helper on its private frame. The second slot holds the
    word to return, including zero when the probe fails. -/
private def clearPath : Guard 2 :=
  let loc : Location (Scope bounded [.destination]) := ⟨1, fun ctx => ctx.bindings 0⟩
  .probe (d := .destination) ⟨1, fun {n} _ xs => .full (probeWord n xs[0]) 1⟩
    (.step (.load loc 1) (.step (.store loc fun _ => .full ⟨0, by decide⟩ 1) Guard.finish))
    Guard.finish

variable {n : Nat}

private def effect (ctx : Scope bounded [] n) (s : State 3 n) : State 3 n × Nat :=
  let args : Vector Word 2 := #v[offset s.vars].push ⟨0, by decide⟩
  -- The helper recovers spare capacity from the lent buffer's capacity.
  let out := (clearPath.run ⟨[], fun i => Fin.elim0 i, n + ctx.spare - n⟩ ⟨s.data, args⟩).val
  -- Arguments, dispatch and result delivery cost five. Initialization
  -- and return cost two each. The checked block accounts for the rest.
  (⟨out.state.data, s.vars.set 2 out.state.vars[1] (by decide)⟩, 5 + (2 + (out.work + 2)))

private theorem effect_eq (ctx : Scope bounded [] n) (s : State 3 n) :
    let out := (Scan.call child).run ctx s
    (out.state, out.work) = effect ctx s := by
  obtain ⟨⟨data, rfl⟩, vars⟩ := s
  rfl

private theorem clear_hit (ctx : Scope bounded [] n) (s : State 3 n) (j : Fin n)
    (ok : probeWord n (offset s.vars) = some j) :
    let out := (Scan.call child).run ctx s
    (out.state, out.work) =
      (⟨s.data.set j.val ⟨0, by decide⟩ j.isLt, s.vars.set 2 s.data[j] (by decide)⟩, 16) := by
  dsimp only
  erw [effect_eq]
  simp [effect, clearPath, Guard.finish, Scope.extend, Path.probe, Path.step, Path.charge,
    Action.load, Action.store, Timed.full, Timed.map, Timed.bind, Timed.add, ok]
  exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- The caller and the helper probe the same word. On a hit the original
    edit spends five steps and the helper call spends sixteen. -/
private theorem visits : (compiled false).path.Refines (compiled true).path := by
  rw [path_eq, path_eq]
  unfold path
  refine Path.Refines.branch Path.Refines.stop ?_ _
  refine ⟨by decide, fun {n} ctx s => ?_⟩
  dsimp only [Path.probe, Timed.full]
  cases ok : probeWord _ (offset s.vars) with
  | none => exact ⟨rfl, rfl, Nat.le_refl _, Nat.zero_le _⟩
  | some j =>
    let entry : Scope bounded [] n := ⟨ctx.base, fun i => Fin.elim0 i, ctx.spare⟩
    obtain ⟨same, work⟩ := Prod.mk.inj (clear_hit entry s j ok)
    refine ⟨?_, rfl, ?_, Nat.zero_le _⟩
    · exact congrArg (fun state => (finish.run (ctx.extend j) state).val.state) same.symm
    · change 18 ≤ 4 + (((Scan.call child).run entry s).work + 9)
      rw [work]
      decide

private def scan (extracted : Bool) :=
  (compiled extracted).finish ⟨.destination, .param⟩ (by decide)
    (by cases extracted <;> rfl) (by cases extracted <;> rfl)

private def input : Frame 1 3 :=
  ((prepareLocals (collectCounts true)).toOption.get (by rfl)).frame

private def body (extracted : Bool) : Routine 3 true :=
  .fixed (.bounded (scan extracted) (.exit (.immediate fun xs => xs[1])))

private def program (extracted : Bool) := ((body extracted).init input).normalize.code

def linked (extracted : Bool) : Except String (Program 1 true) := do
  let table ← link (source extracted)
  let f ← table.target "collectCounts"
  if n : f.decl.params.length = 1 then
    if r : f.decl.returnsWord = true then return n ▸ r ▸ f.code
  throw "unexpected signature for collectCounts"

/-- The linker installs the very scans used in the per-visit proof. -/
private theorem link_eq (extracted : Bool) : linked extracted = .ok (program extracted) := by
  cases extracted <;> rfl

/-- On every buffer and starting word, extracting the helper preserves
    the returned count and final buffer. The original costs no more. -/
theorem linked_refines :
    ∃ original extracted, linked false = .ok original ∧ linked true = .ok extracted ∧
      Program.Refines original extracted ∧ original.depth = 0 ∧ extracted.depth = 1 ∧
      ∀ len, original.bound.eval len = 11 * len + 17 ∧
        extracted.bound.eval len = 17 * len + 17 := by
  refine ⟨_, _, link_eq false, link_eq true, ?_, rfl, rfl, ?_⟩
  · have loops : (scan false).Refines (scan true) :=
      ⟨visits.depth, fun ctx s => visits.scan ctx _ s⟩
    have bodies : (body false).code.Refines (body true).code :=
      ((Tail.Refines.refl _).bounded loops).plain
    exact (Routine.normalize_refines _).1.trans
      ((Routine.init_refines bodies input).trans (Routine.normalize_refines _).2)
  · intro len
    change 17 + len * 11 = 11 * len + 17 ∧ 17 + len * 17 = 17 * len + 17
    omega

end V.Borrow.StrideEdit
