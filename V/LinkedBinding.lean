import V.CheckedBinding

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

def words : Vector Word 1 := #v[⟨7, by decide⟩]
def before : Elaborated 1 .array (.pair .cell .array) := .save (.param 0)
def after : Elaborated 1 (.pair .cell .array) .array :=
  let done : Elaborated 2 .array .array := .proved Code.Responsive.skip
  done.map (Code.takeWord done.code) Code.Ready.takeWord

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

theorem checked :
    ∃ result, Replacement.check (stage false) (stage true) [] [] = .ok result :=
  ⟨_, ok_get _ (by decide +kernel)⟩

def submitted (b : Bool) : Body 1 .array .array := by
  cases b
  · with_unfolding_all exact (submit false).body
  · with_unfolding_all exact (submit true).body

theorem resolves (b : Bool) :
    ResolvesOwner (table b).owners "submit" [7] (a := .array) (b := .array) words
      (submitted b) := by
  cases b
  · with_unfolding_all
      exact ResolvesOwner.resolved (fs := (table false).owners) (fn := "submit") (values := [7])
        (submit false) words (by with_unfolding_all rfl)
  · with_unfolding_all
      exact ResolvesOwner.resolved (fs := (table true).owners) (fn := "submit") (values := [7])
        (submit true) words (by with_unfolding_all rfl)

def spec (b : Bool) :=
  ((stage b).interface ((stage b).output.publicExits [])).toOption.get
    (by cases b <;> decide +kernel)

theorem spec_ok (b : Bool) :
    (stage b).interface ((stage b).output.publicExits []) = .ok (spec b) :=
  ok_get _ (by cases b <;> decide +kernel)

/-- The block shape expected by the substitution theorem. -/
def wrapped (b : Bool) : Elaborated 1 .array .array := by
  cases b
  · with_unfolding_all
      exact before.seq ((Elaborated.contract (stage false) (spec false).val (spec false).property #v[]).seq after)
  · with_unfolding_all
      exact before.seq ((Elaborated.contract (stage true) (spec true).val (spec true).property #v[]).seq after)

/-- The linker produced exactly this block in either table. -/
theorem compiled (b : Bool) : (wrapped b).code = submitted b := by
  cases b <;> with_unfolding_all rfl

-- Transport the candidate's call across the signature checks without
-- comparing either private implementation.
private theorem cast_call {k i j : Nat} {a b c d : Port}
    (g : Vector (Operand k) i → Elaborated k a b)
    (arity : i = j) (input : a = c) (output : b = d)
    (xs : Vector (Operand k) j) (ys : Vector (Operand k) i)
    (same : HEq xs ys) :
    HEq (input ▸ output ▸ g (arity.symm ▸ xs) : Elaborated k c d) (g ys) := by
  subst i a b
  cases same
  rfl

private theorem checked_client :
    (funded (table false)).BothAdmitted [] (table true) (call (table false)) words
      (wrapped false) (wrapped true) := by
  obtain ⟨_, hc⟩ := checked
  obtain ⟨arity, input, output, ref, alt, hr, ha, both⟩ :=
    (funded (table false)).checked_binding [] (table true) (call (table false)) words
      hc (by with_unfolding_all exact #v[]) (by with_unfolding_all exact before)
        (by with_unfolding_all exact after)
  have href : ref = spec false := Except.ok.inj (hr.symm.trans (spec_ok false))
  have halt : alt = spec true := Except.ok.inj (ha.symm.trans (spec_ok true))
  subst ref alt
  have h := cast_call (k := 1) (Elaborated.contract (stage true) (spec true).val (spec true).property)
    arity input output (by with_unfolding_all exact #v[]) (by with_unfolding_all exact #v[])
    (by with_unfolding_all rfl)
  with_unfolding_all
    have casted := @eq_of_heq (Elaborated 1 (.pair .cell .array) (.pair .cell .array)) _ _ h
    let holds := fun x : Elaborated 1 (.pair .cell .array) (.pair .cell .array) =>
      (funded (table false)).BothAdmitted [] (table true) (call (table false)) words
        (wrapped false) (before.seq (x.seq after))
    exact Eq.mp (congrArg holds casted) both

/-- The allowance displayed for a call to the linked client on this input.
The literal argument has no additional read charge. -/
def clientAllowance (b : Bool) : CallAllowance := by
  cases b
  · with_unfolding_all exact callAllowance (submit false) words Buffer.empty
  · with_unfolding_all exact callAllowance (submit true) words Buffer.empty

/-- The provider promises four credits and one scratch cell. The client
adds three credits and a cell to save the sample, plus one dispatch. -/
theorem allowance (b : Bool) :
    let a := clientAllowance b
    a.freeCells = 2 ∧ a.grant = 8 ∧ a.frames = 2 := by
  cases b <;> decide +kernel

def admitted (b : Bool) : Prop :=
  (call (table false)).Admitted { funded (table false) with functions := table b }
    [] words (submitted b)

/-- Both links admit the same source binding, including installation,
balance and audit settlement. No equality of returned owners is assumed. -/
theorem settled : admitted false ∧ admitted true := by
  have result := checked_client (by with_unfolding_all exact resolves false)
    (by with_unfolding_all exact resolves true)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  with_unfolding_all exact result

end V.Pool.LinkedBinding
