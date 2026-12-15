import V.ArrayChecker

namespace V.Borrow

/-! Refinement after admission, at equal free space. The two proofs of
    payment can use different bounds. Compare actual steps and frames on
    each path, including refusal, before transferring a caller's bound. -/

variable {k j : Nat} {r s room : Bool} {b : Buffer}
  {space c d c' d' : Nat}

structure Outcome.Refines (opt : Outcome b space c d r) (src : Outcome b space c' d' r) : Prop where
  result : opt.result = src.result
  after : opt.after = src.after
  scratch : opt.scratch = src.scratch
  work : opt.work ≤ src.work
  peak : opt.peak.val ≤ src.peak.val

/-- The same completion (including the returned word or refusal), initialized
    contents, capacity and scratch, at no greater work or frame depth. -/
structure Program.Refines (opt src : Program k r) : Prop where
  depth : opt.depth ≤ src.depth
  run : ∀ b args space, (opt.run b args space).Refines (src.run b args space)

structure TailOut.Refines {b' : Buffer} (opt : TailOut b c d room r) (src : TailOut b' c' d' room r) : Prop where
  result : opt.result = src.result
  after : opt.after = src.after
  work : opt.work ≤ src.work
  peak : opt.peak.val ≤ src.peak.val

/-- A tail may use the very same spare-slot permission as its source. -/
structure Tail.Refines (opt src : Tail k room r) : Prop where
  depth : opt.depth ≤ src.depth
  run : ∀ b args slot, (opt.run b args slot).Refines (src.run b args slot)

namespace Program

variable {p q t : Program k r}

theorem Refines.refl (p : Program k r) : p.Refines p :=
  ⟨Nat.le_refl _, fun _ _ _ => ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩⟩

theorem Refines.trans (h : p.Refines q) (g : q.Refines t) : p.Refines t := by
  refine ⟨Nat.le_trans h.depth g.depth, fun b args space => ?_⟩
  have x := h.run b args space
  have y := g.run b args space
  exact ⟨x.result.trans y.result, x.after.trans y.after, x.scratch.trans y.scratch,
    Nat.le_trans x.work y.work, Nat.le_trans x.peak y.peak⟩

/-- The source's ordinary and spare-slot promises still pay for this run,
    even when the optimized implementation publishes a different estimate. -/
theorem Refines.entryPaid (h : p.Refines q) (b : Buffer) (args : Vector Word k) (space : Nat) :
    (p.run b args space).work ≤ q.entryCost b.data.size b.capacity :=
  Nat.le_trans (h.run b args space).work (q.entryPaid b args space)

theorem reprice_refines (p : Program k r) (cost spare : Cost)
    (h : ∀ n, p.bound.eval n ≤ cost.eval n)
    (hs : ∀ b args space, b.data.size < b.capacity →
      (p.run b args space).work ≤ spare.eval b.data.size) :
    (p.reprice cost spare h hs).Refines p ∧ p.Refines (p.reprice cost spare h hs) := by
  constructor <;> exact ⟨Nat.le_refl _, fun _ _ _ => ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩⟩

theorem exportBound_refines (p : Program k r) (cost : Cost)
    (h : ∀ n, p.bound.eval n ≤ cost.eval n) :
    (p.exportBound cost h).Refines p ∧ p.Refines (p.exportBound cost h) :=
  p.reprice_refines cost cost h fun b args space _ => Nat.le_trans (p.run b args space).paid (h _)

theorem Refines.forwardTimed (h : p.Refines q) (cost : Nat) (pass : Vector Word j → Timed (Vector Word k) cost)
    (dispatch : d ≤ d') :
    (p.forwardTimed cost pass d).Refines (q.forwardTimed cost pass d') := by
  refine ⟨Nat.add_le_add dispatch h.depth, fun b args space => ?_⟩
  have x := h.run b (pass args).val space
  exact ⟨x.result, x.after, x.scratch, Nat.add_le_add (Nat.add_le_add_right dispatch (pass args).spent) x.work,
    Nat.add_le_add dispatch x.peak⟩

theorem Refines.guardReturn (h : p.Refines q) (test : Condition (Vector Word k))
    (ret : Exit (Vector Word k) r) :
    (guardReturn test ret p).Refines (guardReturn test ret q) := by
  refine ⟨h.depth, fun b args space => ?_⟩
  dsimp only [Program.guardReturn]
  split
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · have x := h.run b args space
    exact ⟨x.result, x.after, x.scratch, Nat.add_le_add_left x.work _, x.peak⟩

end Program

private theorem max_le_max {a b c d : Nat} (x : a ≤ c) (y : b ≤ d) : max a b ≤ max c d := by omega

namespace Tail

variable {p q t : Tail k room r}

theorem Refines.refl (p : Tail k room r) : p.Refines p :=
  ⟨Nat.le_refl _, fun _ _ _ => ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩⟩

theorem Refines.trans (h : p.Refines q) (g : q.Refines t) : p.Refines t := by
  refine ⟨Nat.le_trans h.depth g.depth, fun b args slot => ?_⟩
  have x := h.run b args slot
  have y := g.run b args slot
  exact ⟨x.result.trans y.result, x.after.trans y.after, Nat.le_trans x.work y.work,
    Nat.le_trans x.peak y.peak⟩

theorem reprice_refines (p : Tail k room r) (cost : Cost)
    (h : ∀ n, p.bound.eval n ≤ cost.eval n) :
    (p.reprice cost h).Refines p ∧ p.Refines (p.reprice cost h) := by
  constructor <;> exact ⟨Nat.le_refl _, fun _ _ _ => ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩⟩

theorem exportBound_refines (p : Tail k room r) (cost : Cost)
    (h : ∀ n, p.bound.eval n ≤ cost.eval n) :
    (p.exportBound cost h).Refines p ∧ p.Refines (p.exportBound cost h) := by
  constructor <;> exact ⟨Nat.le_refl _, fun _ _ _ => ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩⟩

theorem Refines.allowSpare {p q : Tail k false r} (h : p.Refines q) :
    (p.allowSpare (room := room)).Refines q.allowSpare := by
  refine ⟨h.depth, fun b args _ => ?_⟩
  have x := h.run b args (by simp)
  exact ⟨x.result, x.after, x.work, x.peak⟩

theorem Refines.assign (h : p.Refines q) (update : Vector Word k → Vector Word k)
    (cost : c ≤ c') : (assign c update p).Refines (assign c' update q) := by
  refine ⟨h.depth, fun b args slot => ?_⟩
  have x := h.run b (update args) slot
  exact ⟨x.result, x.after, Nat.add_le_add cost x.work, x.peak⟩

theorem Refines.plain {p q : Tail k false r} (h : p.Refines q) :
    (Program.plain p).Refines (Program.plain q) := by
  refine ⟨h.depth, fun b args _ => ?_⟩
  have x := h.run b args (by simp)
  exact ⟨congrArg Completion.ok x.result, x.after, rfl, x.work, x.peak⟩

theorem Refines.reserve {p q : Tail k true r} (h : p.Refines q) :
    (Program.reserve p).Refines (Program.reserve q) := by
  refine ⟨h.depth, fun b args space => ?_⟩
  dsimp only [Program.reserve]
  split
  · rename_i spare
    have x := h.run b args (fun _ => spare)
    exact ⟨congrArg Completion.ok x.result, x.after, rfl, Nat.add_le_add_left x.work _, x.peak⟩
  · split
    · have room : b.data.size < max 1 (2 * b.capacity) := by have := b.fits; omega
      have x := h.run ⟨b.data, _, Nat.le_of_lt room⟩ args (fun _ => room)
      exact ⟨congrArg Completion.ok x.result, x.after, rfl,
        Nat.add_le_add_left (Nat.add_le_add_left x.work _) _, x.peak⟩
    · exact ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem Refines.push {p q : Tail k false r} (h : p.Refines q)
    (value : Vector Word k → Timed Word cost) :
    (push value p).Refines (push value q) := by
  refine ⟨h.depth, fun b args slot => ?_⟩
  have x := h.run ⟨b.data.push (value args).val, b.capacity,
    by rw [Array.size_push]; exact slot rfl⟩ args (by simp)
  exact ⟨x.result, x.after, Nat.add_le_add_left x.work _, x.peak⟩

theorem Refines.forward {p q : Tail k false r} (h : p.Refines q) (cost : Nat)
    (pass : Vector Word j → Vector Word k) (dispatch : d ≤ d') :
    (p.forward cost pass d).Refines (q.forward cost pass d') := by
  refine ⟨Nat.add_le_add dispatch h.depth, fun b args _ => ?_⟩
  have x := h.run b (pass args) (by simp)
  exact ⟨x.result, x.after, Nat.add_le_add (Nat.add_le_add_right dispatch cost) x.work,
    Nat.add_le_add dispatch x.peak⟩

theorem Refines.guardReturn (h : p.Refines q) (test : Condition (Vector Word k))
    (ret : Exit (Vector Word k) r) :
    (guardReturn test ret p).Refines (guardReturn test ret q) := by
  refine ⟨h.depth, fun b args slot => ?_⟩
  dsimp only [Tail.guardReturn]
  split
  · exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · have x := h.run b args slot
    exact ⟨x.result, x.after, Nat.add_le_add_left x.work _, x.peak⟩

theorem Refines.branch {u v : Tail k room r} (yes : p.Refines q) (no : u.Refines v)
    (test : Condition (Vector Word k)) :
    (branch test p u).Refines (branch test q v) := by
  refine ⟨max_le_max yes.depth no.depth, fun b args slot => ?_⟩
  dsimp only [Tail.branch]
  split
  · have x := yes.run b args slot
    exact ⟨x.result, x.after, Nat.add_le_add_left x.work _, x.peak⟩
  · have x := no.run b args slot
    exact ⟨x.result, x.after, Nat.add_le_add_left x.work _, x.peak⟩

private theorem Refines.resume (rest : p.Refines q) (slot : room = true → b.data.size < b.capacity)
    {x y : Body.Pass k b.data.size r} (same : x = y)
    (left : x.work ≤ c ∧ (x.returned = none → x.work + p.bound.eval b.data.size ≤ c))
    (right : y.work ≤ c' ∧ (y.returned = none → y.work + q.bound.eval b.data.size ≤ c')) :
    (p.resume b slot x c left).val.Refines (q.resume b slot y c' right).val := by
  subst y
  dsimp only [Tail.resume]
  split
  · exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · have out := rest.run ⟨x.data.toArray, b.capacity, by simpa using b.fits⟩ x.args
      (by simpa using slot)
    exact ⟨out.result, out.after, Nat.add_le_add_left out.work _, out.peak⟩

/-- Either machine can choose either visit estimate. All element writes,
    early returns and the choice to enter the continuation agree. -/
theorem Refines.each (rest : p.Refines q) (body : Body k r) (reverse : Bool) (a b : LoopRule) :
    (each (a.apply body) p reverse).Refines (each (b.apply body) q reverse) := by
  have same : (a.apply body).run = (b.apply body).run := by cases a <;> cases b <;> rfl
  refine ⟨rest.depth, fun buf args slot => ?_⟩
  exact rest.resume slot (Body.scan_congr same buf.data.toVector args reverse)
    ((a.apply body).scan_cost _ _ p.bound reverse) ((b.apply body).scan_cost _ _ q.bound reverse)

/-- The continuation's slot proof may depend on the callee's output. -/
private theorem Refines.continueWith (h : p.Refines q) {a b : Buffer} (same : a = b)
    {xs ys : Vector Word k} (args : xs = ys)
    (left : room = true → a.data.size < a.capacity)
    (right : room = true → b.data.size < b.capacity) :
    (p.run a xs left).Refines (q.run b ys right) := by
  subst b ys
  exact h.run a xs left

theorem Refines.call {f g : Tail j false s} (callee : f.Refines g)
    (dest : Destination k s) (cost : Nat) (pass : Vector Word k → Timed (Vector Word j) cost)
    (rest : p.Refines q) (dispatch : d ≤ d') :
    (f.call dest cost pass p d).Refines (g.call dest cost pass q d') := by
  refine ⟨max_le_max (Nat.add_le_add dispatch callee.depth) rest.depth,
    fun b args slot => ?_⟩
  have sub := callee.run b (pass args).val (by simp)
  have keep (t : Tail j false s) : room = true →
      (t.run b (pass args).val (by simp)).after.data.size < (t.run b (pass args).val (by simp)).after.capacity := by
    intro hr
    have len := (t.run b (pass args).val (by simp)).length
    rw [(t.run b (pass args).val (by simp)).capacity]
    simp only [Bool.toNat_false, Nat.add_zero] at len
    exact Nat.lt_of_le_of_lt len.2 (slot hr)
  have out := rest.continueWith sub.after (congrArg (fun v => dest.store v args) sub.result) (keep f) (keep g)
  have fee := Nat.add_le_add_right (Nat.add_le_add_right dispatch (pass args).spent) s.toNat
  exact ⟨out.result, out.after, Nat.add_le_add (Nat.add_le_add fee sub.work) out.work,
    max_le_max (Nat.add_le_add dispatch sub.peak) out.peak⟩

end Tail

/-- A failed call skips the continuation on both machines. A successful
    call supplies identical words and storage to the two continuations. -/
theorem Program.Refines.bind {p q : Tail k false r} {f g : Program j s}
    (callee : f.Refines g) (dest : Tail.Destination k s) (cost : Nat)
    (pass : Vector Word k → Timed (Vector Word j) cost) (rest : p.Refines q) (dispatch : d ≤ d') :
    (f.bind dest cost pass p d).Refines (g.bind dest cost pass q d') := by
  refine ⟨max_le_max (Nat.add_le_add dispatch callee.depth) rest.depth,
    fun b args space => ?_⟩
  have sub := callee.run b (pass args).val space
  have fee := Nat.add_le_add (Nat.add_le_add_right dispatch (pass args).spent) sub.work
  have peak := Nat.add_le_add dispatch sub.peak
  have same := sub.result
  dsimp only [Program.bind]
  split <;> split
  · exact ⟨rfl, sub.after, sub.scratch, Nat.add_le_add_right fee _, peak⟩
  · rename_i left _ right
    rw [left, right] at same
    contradiction
  · rename_i _ left right
    rw [left, right] at same
    contradiction
  · rename_i x left y right
    rw [left, right] at same
    obtain rfl := Completion.ok.inj same
    have out := rest.continueWith sub.after (rfl : dest.store x args = _) (by simp) (by simp)
    exact ⟨congrArg Completion.ok out.result, out.after, sub.scratch,
      Nat.add_le_add fee (Nat.add_le_add_left out.work _), max_le_max peak out.peak⟩

theorem Program.Refines.init {p q : Program k r} (h : p.Refines q)
    (cost : Nat) (prepare : Vector Word j → Timed (Vector Word k) cost) :
    (p.init cost prepare).Refines (q.init cost prepare) := by
  refine ⟨h.depth, fun b args space => ?_⟩
  have x := h.run b (prepare args).val space
  exact ⟨x.result, x.after, x.scratch, Nat.add_le_add_left x.work _, x.peak⟩

namespace Routine

theorem normalize_refines (p : Routine k r) :
    p.normalize.code.Refines p.code ∧ p.code.Refines p.normalize.code := by
  cases p with
  | fixed t =>
    have h := Tail.reprice_refines t t.bound.normalize fun n =>
      Nat.le_of_eq (Cost.eval_normalize _ n).symm
    exact ⟨h.1.plain, h.2.plain⟩
  | growing t =>
    exact t.reprice_refines t.bound.normalize t.spareBound.normalize
      (fun n => Nat.le_of_eq (Cost.eval_normalize _ n).symm)
      (fun b args space room => by rw [Cost.eval_normalize]; exact t.sparePaid b args space room)

theorem init_refines {p q : Routine k r} (h : p.code.Refines q.code)
    (input : Frame j k) : (p.init input).code.Refines (q.init input).code := by
  have x := h.init input.cost input.timed
  refine ⟨?_, fun b args space => ?_⟩
  · cases p <;> cases q <;> simpa [init, code, Program.init, Tail.init, Program.plain] using x.depth
  · have out := x.run b args space
    cases p <;> cases q <;> refine ⟨out.result, out.after, out.scratch, out.work, ?_⟩ <;>
      simpa [init, code, Program.init, Tail.init, Program.plain] using out.peak

/-- The compiler installs an argument frame for both fixed and growing
    helpers. Choosing dispatch zero removes one tick and a nested frame. -/
theorem forwardFrame_refines {p q : Routine k r} (h : p.code.Refines q.code)
    (input : Frame j k) (dispatch : d ≤ d') :
    (p.forwardFrame input d).code.Refines (q.forwardFrame input d').code := by
  cases p <;> cases q <;> exact
    h.forwardTimed (input.cost + r.toNat) (fun args => (input.timed args).add r.toNat) dispatch

end Routine

/-- Forward a fallible word result instead of storing it into a local just
    to return it. The refusal path still returns the original owner. -/
theorem Program.forward_refines_bind (callee : Program j true) (i : Fin k) (cost : Nat)
    (pass : Vector Word k → Timed (Vector Word j) cost) (dispatch : Nat) :
    (callee.forwardTimed (cost + 1) (fun args => (pass args).add 1) dispatch).Refines
      (callee.bind (.into i) cost pass (.exit (.immediate fun xs => xs[i])) dispatch) := by
  refine ⟨Nat.le_max_left _ _, fun b args space => ?_⟩
  dsimp only [Program.forwardTimed, Program.bind, Timed.add]
  split
  · rename_i full
    exact ⟨full, rfl, rfl, by dsimp; omega, Nat.le_refl _⟩
  · rename_i value ok
    cases value
    refine ⟨?_, rfl, rfl, ?_, Nat.le_max_left _ _⟩
    · simp [Tail.exit, Exit.immediate, Exit.word, Timed.full, Tail.Destination.store, ok]
    · dsimp [Tail.exit, Exit.immediate, Exit.word, Timed.full]
      omega

namespace Forwarding

private def append : ArrayFn := {
  name := "append", array := "a", params := ["x"], budget := none, returnsWord := true
  body := [.reserve "a", .push "a" (.var "x"), .ret (some (.var "x"))] }

private def caller (forward : Bool) : ArrayFn := {
  name := "caller", array := "a", params := ["x"], budget := none, returnsWord := true
  body := if forward then [.forward "append" "a" [.var "x"]]
    else [.tryCall "append" "a" [.var "x"] (some "x"), .ret (some (.var "x"))] }

/-- Link a reserving append and its caller. The source switch controls
    whether the caller forwards the result. The target switch controls
    dispatch pricing independently. -/
def linked (forward inlineCalls : Bool) : Except String (Program 1 true) := do
  let table ← linkWith inlineCalls {
    steps := 0, cells := 0, frames := 0, slots := 0, body := []
    functions := [append, caller forward] }
  let some f := table.functions.find? (·.decl.name == "caller") | throw "missing caller"
  if n : f.decl.params.length = 1 then
    if r : f.decl.returnsWord = true then return n ▸ r ▸ f.code
  throw "unexpected signature"

private def wrap (p : Program 1 true) : Program 1 true :=
  ((Routine.growing p).init ⟨0, fun xs => .full xs 0, Vector.ofFn Linear.Operand.param,
    fun args i => by simp [Linear.Operand.read, Timed.full]⟩).normalize.code

private theorem wrap_refines {p q : Program 1 true} (h : p.Refines q) :
    (wrap p).Refines (wrap q) := by
  exact (Routine.normalize_refines _).1.trans
    ((Routine.init_refines (p := .growing p) (q := .growing q) h _).trans
      (Routine.normalize_refines _).2)

private theorem savings (child : Program 1 true) (pass : Vector Word 1 → Timed (Vector Word 1) 1)
    (b : Buffer) (args : Vector Word 1) (space : Nat) :
    let opt := (child.forwardTimed 2 (fun xs => (pass xs).add 1) 0).run b args space
    let src := (child.bind (.into 0) 1 pass (.exit (.immediate fun xs => xs[0])) 1).run b args space
    opt.work + (if opt.full then 1 else 3) = src.work := by
  dsimp only [Program.bind]
  symm
  split <;> rename_i status <;>
    simp [Program.forwardTimed, Timed.add, Outcome.full, status, Completion.isFull, Tail.exit, Exit.immediate, Exit.word, Timed.full] <;> omega

/-- Inlining the original caller saves a dispatch on both paths. Forwarding
    then removes the local write and return expression on success only.
    These are the actual linked programs for all buffers, words and spaces. -/
theorem linked_refines :
    ∃ opt inlined src, linked true true = .ok opt ∧ linked false true = .ok inlined ∧
      linked false false = .ok src ∧ Program.Refines opt inlined ∧ Program.Refines inlined src ∧
      opt.depth + 1 = src.depth ∧ ∀ b args space,
        let out := opt.run b args space
        out.work + (if out.full then 1 else 3) = (src.run b args space).work := by
  let ret : Tail 1 false true := .exit (.immediate fun xs => xs[0])
  let child := wrap (.reserve (.push (fun xs => .full xs[0] 1) ret))
  let input : Frame 1 1 := (prepareCall (caller true) append [.var "x"]).toOption.get (by decide)
  let read : Vector Word 1 → Timed (Vector Word 1) 1 := input.timed
  let opt := child.forwardTimed 2 (fun xs => (read xs).add 1) 0
  let inlined := child.bind (.into 0) 1 read ret 0
  let src := child.bind (.into 0) 1 read ret 1
  refine ⟨wrap opt, wrap inlined, wrap src, rfl, rfl, rfl, ?_⟩
  refine ⟨wrap_refines (child.forward_refines_bind 0 1 read 0),
    wrap_refines ((Program.Refines.refl child).bind (.into 0) 1 read (Tail.Refines.refl ret)
      (show 0 ≤ 1 by decide)), rfl, ?_⟩
  simpa only [src, ret, wrap, Routine.init, Routine.normalize, Routine.code, Program.init, Program.reprice,
    Nat.zero_add, Timed.full, Outcome.full] using! savings child read

end Forwarding

end V.Borrow
