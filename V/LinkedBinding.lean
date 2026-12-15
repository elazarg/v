import V.SourceBinding

namespace V.Pool.LinkedBinding
open Linear

/-! A primitive-only source library. The direct stage returns its input.
The buffered stage also allocates and releases a scratch cell. The client
saves a word, calls through their common contract and consumes the saved
cell. Only the provider's source varies between the two links. -/

def provider (buffered : Bool) : OwnFn := {
  name := "stage", input := .pair "cell" "array", output := .pair "cell" "array", params := []
  hints := [{ grant := some (.lit 4), extra := some (.lit 1), frames := some 1 }]
  progress := some (.lit 1)
  body := if buffered then [.save (.lit 0), .take "unused"] else [] }

def client : OwnFn := {
  name := "submit", input := "array", output := "array", params := ["sample"]
  body := [.save (.var "sample"), .call .contract "stage" [], .take "saved"] }

def source (buffered : Bool) : Pool := {
  steps := 10, cells := 3, slots := 0, frames := 2,
  owners := [provider buffered, client]
  body := [] }

-- Reduce the actual linker and executable checks in the kernel.
set_option maxRecDepth 3000
set_option maxHeartbeats 400000
set_option smartUnfolding false

private theorem ok_get {α : Type} (x : Except String α) (h : x.toOption.isSome) :
    x = .ok (x.toOption.get h) := by cases x <;> first | rfl | contradiction

def table (b : Bool) : Borrow.Table :=
  (Borrow.link (source b)).toOption.get (by cases b <;> decide +kernel)

theorem linked (b : Bool) : Borrow.link (source b) = .ok (table b) :=
  ok_get _ (by cases b <;> decide +kernel)

def stage (b : Bool) := (table b).owners[0]'(by cases b <;> decide +kernel)
def submit (b : Bool) := (table b).owners[1]'(by cases b <;> decide +kernel)

theorem distinct : table false ≠ table true := by
  intro same
  have lengths := congrArg (fun t : Borrow.Table => t.owners.map (·.decl.body.length)) same
  have left : (table false).owners.map (·.decl.body.length) = [0, 3] := by decide +kernel
  have right : (table true).owners.map (·.decl.body.length) = [2, 3] := by decide +kernel
  exact absurd (left.symm.trans (lengths.trans right)) (by decide)

def before : Elaborated 1 .array (.pair .cell .array) := .save (.param 0)
def after : Elaborated 1 (.pair .cell .array) .array :=
  let done : Elaborated 2 .array .array := .proved Code.Responsive.skip
  done.map (Code.takeWord done.code) Code.Ready.takeWord

theorem checked :
    ∃ result, Replacement.check (stage false) (stage true) [] [] = .ok result :=
  ⟨_, ok_get _ (by decide +kernel)⟩

def submitted (b : Bool) : Body 1 .array .array := by
  cases b
  · with_unfolding_all exact (submit false).body
  · with_unfolding_all exact (submit true).body

def spec (b : Bool) :=
  ((stage b).interface ((stage b).output.publicExits [])).toOption.get
    (by cases b <;> decide +kernel)

theorem spec_ok (b : Bool) :
    (stage b).interface ((stage b).output.publicExits []) = .ok (spec b) :=
  ok_get _ (by cases b <;> decide +kernel)

def stageCall (b : Bool) : Elaborated 1 (.pair .cell .array) (.pair .cell .array) := by
  cases b
  · with_unfolding_all
      exact Elaborated.contract (stage false) (spec false).val (spec false).property #v[]
  · with_unfolding_all
      exact Elaborated.contract (stage true) (spec true).val (spec true).property #v[]

def wrapped (b : Bool) := before.seq ((stageCall b).seq after)

/-- The linker produced exactly this block in either table. -/
theorem compiled (b : Bool) : (wrapped b).code = submitted b := by
  cases b <;> with_unfolding_all rfl

/-- One table lookup covers all possible sample values. -/
theorem resolves (b : Bool) : LinksOwner (table b) "submit" (wrapped b) := by
  intro xs
  rw [compiled]
  cases b
  · with_unfolding_all
      exact ResolvesOwner.of_find (fs := (table false).owners) (name := "submit")
        (submit false) (by with_unfolding_all rfl) xs
  · with_unfolding_all
      exact ResolvesOwner.of_find (fs := (table true).owners) (name := "submit")
        (submit true) (by with_unfolding_all rfl) xs

theorem refines : (wrapped false).Refines (wrapped true) := by
  obtain ⟨_, hc⟩ := checked
  have stageRefines : (stageCall false).Refines (stageCall true) := by
    with_unfolding_all
      exact contract_refines hc (spec_ok false) (spec_ok true) #v[] #v[] (by rfl)
        (stageCall false) (stageCall true) (by rfl) (by rfl) (by rfl) (by rfl)
  exact (Elaborated.Refines.refl before).seq (stageRefines.seq (.refl after))

/-- The pool computes the allowance from the linked declaration. -/
def clientAllowance (b : Bool) (w : Word) (x : Buffer) : CallAllowance := by
  cases b
  · with_unfolding_all exact callAllowance (submit false) #v[w] x
  · with_unfolding_all exact callAllowance (submit true) #v[w] x

/-- Dispatch adds one credit to the client's three and the provider's
    four. The saved sample and the provider's scratch cell coexist. -/
theorem allowance (b : Bool) (w : Word) (x : Buffer) :
    let a := clientAllowance b w x
    a.freeCells = 2 ∧ a.grant = 8 ∧ a.frames = 2 := by
  cases b <;> with_unfolding_all
    refine ⟨Form.eval_const 2 (Owned.cells x - 1) #v[w], ?_, rfl⟩
    -- Specializing the grant to a literal sample leaves a zero coefficient.
    change (Upper.single (.const (0 * w.val + 8))).eval (Owned.cells x - 1) #v[w] = 8
    simp

/-- Both links settle at any funded prefix with a valid array binding.
    Only the argument read cost is added to the eight-credit grant. -/
theorem settle {p : Pool} (plan : Plan p) (env : List Entry)
    (c : OwnerBinding plan.state.store .array .array) (w : Word)
    (fn : c.fn = "submit") (args : c.values = [w.val])
    (space : 2 ≤ p.cells - plan.state.store.cells)
    (steps : c.reads + 8 ≤ plan.state.free) (frames : 2 ≤ p.frames) :
    c.Admitted { plan with functions := table false } env #v[w] (submitted false) ∧
    c.Admitted { plan with functions := table true } env #v[w] (submitted true) := by
  obtain ⟨cells, grant, depth⟩ := allowance false w c.taken.value
  rw [← cells] at space
  rw [← grant] at steps
  rw [← depth] at frames
  rw [← compiled, ← compiled]
  with_unfolding_all
    exact plan.settle_links env c #v[w] (resolves false) (resolves true) refines fn args
      space steps frames

def words : Vector Word 1 := #v[⟨7, by decide⟩]

-- Use the actual pool operations for the common prefix. Changing
-- functions leaves the prefix state and its audit intact.
def setup (t : Borrow.Table) : Except String (Plan (source false)) := do
  let p ← (start (source false) t).append [] (.draw 10)
  p.append [] (.array "a")

def funded (t : Borrow.Table) := (setup t).toOption.get (by with_unfolding_all rfl)

def call (t : Borrow.Table) : OwnerBinding (funded t).state.store .array .array := {
    dest := "a", fn := "submit", source := "a", args := [.lit 7]
    values := [7], inputs := .leaf "a", outputs := .leaf "a"
    taken := ⟨Buffer.empty, .empty, by with_unfolding_all exact .refl _⟩
    read := rfl, input := rfl, output := rfl, take := by with_unfolding_all rfl
    fresh := by simp [Pattern.names, Store.empty] }

def admitted (b : Bool) : Prop :=
  (call (table false)).Admitted { funded (table false) with functions := table b }
    [] words (submitted b)

/-- Both links admit the same source binding, including installation,
balance and audit settlement. No equality of returned owners is assumed. -/
theorem settled : admitted false ∧ admitted true := by
  exact settle (funded (table false)) [] (call (table false)) ⟨7, by decide⟩ rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end V.Pool.LinkedBinding
