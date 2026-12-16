import V.Post
import V.Post.Compare
import V.Resource

open V V.Fact

-- At a given path, both the floor and the net change matter.
example (p : Path) (a b c d : Nat) :
    (Term.ref p a b).le (.ref p c d) = true ↔ b ≤ d ∧ c + b ≤ a + d := by
  change (decide (b ≤ d) && ([(p,a)].all fun (q,k) =>
    [(p,c)].any fun (s,t) => decide (q = s ∧ t + b ≤ k + d))) = true ↔ _
  simp

-- The conjunction of any two lower bounds is their least upper bound.
example (x y z : Amount) :
    (x.join y).le z = true ↔ x.le z = true ∧ y.le z = true := by
  simp only [Amount.le_iff, Amount.eval_join, Nat.max_le, forall_and]

-- Repeated references across calls cannot multiply the residuals.
example : ((Amount.ref [.fst] 2 1).join (.ref [.fst] 0 0)).refs.length = 1 := by decide

-- A caller passed a buffer through two changes. The callee consumes one
-- slot and returns one initialized word. Both references must be rebased.
private def input : Mark :=
  .pair (.atom (.ref [.snd,.fst] 0 2) []) (.atom (.ref [.snd,.snd] 1 0) [])

private def spare : Clause := ⟨[.fst], .lower (.ref [.fst] 1 0), "b.spare", "a.spare", none⟩
private def length : Clause := ⟨[.snd], .lower (.ref [.snd] 0 1), "b.length", "a.length", none⟩

example : publish .buffer [spare, length] input =
    [.pair (.atom (.ref [.snd,.fst] 0 1) []) (.atom (.ref [.snd,.snd] 1 1) [])] := by
  decide

example : Post.resolve .unknown (.ref [.snd] 0 1) = .lit 1 := by decide
example : Post.resolve (.known (.lit 4294967295)) (.ref [] 0 1) =
    .lit 4294967296 := by decide

-- Replacement can increase a floor. It must keep the public names and
-- the resolved input and output addresses even if two labels are aliases.
private def original : Clause := ⟨[.snd], .lower (.ref [.snd]), "b.length", "a.length", none⟩

private def atLeastTwo : Clause := ⟨[.snd], .lower (.lit 2), "b.length", "", none⟩

example : Post.amount input [.snd] [original, atLeastTwo] = .ref [.snd,.snd] 3 2 := by decide
example : Post.amount input [.snd] [atLeastTwo, original] = .ref [.snd,.snd] 3 2 := by decide

-- An upper bound on a result is covariant with its cost ceiling.
-- Guards instead order by inclusion of the set of inputs they cover.
private def ceiling (n : Nat) : Clause :=
  {original with bound := .upper (.ref [.snd] 0 n)}

private def guarded (dir : Direction) (threshold : Nat) : Clause :=
  ⟨[.inr], .tag, "b.right", "", some ⟨[.snd],threshold,"a.length",dir⟩⟩

example : (ceiling 1).covers (ceiling 2) = true := by decide
example : (ceiling 2).covers (ceiling 1) = false := by decide
example : (ceiling 0).covers original = false := by decide
example : (ceiling 0).covers {ceiling 1 with input := "a.alias"} = false := by decide
example : (guarded .upper 2).covers (guarded .upper 1) = true := by decide
example : (guarded .upper 1).covers (guarded .upper 2) = false := by decide
example : (guarded .upper 2).covers (guarded .lower 2) = false := by decide

-- A missing exit discharges both bounds. Unknown data proves neither.
example : Post.proves (.inr .unknown) {ceiling 0 with path := [.inl]} = true := by decide
example : Post.proves .unknown {ceiling 0 with path := [.inl]} = false := by decide
example : Post.resolveUpper .unknown (.ref [.snd] 0 1) = [] := by decide
example : Post.resolveUpper (.atom (.lit 0) [.lit 3, .ref [.fst] 1 0]) (.ref [] 0 2) =
    [.lit 5, .ref [.fst] 1 2] := by decide

def main : IO Unit := do
  unless length.covers original && !(original.covers length) do
    throw (IO.userError "wrong ordering for stronger length guarantee")
  unless length.covers ⟨[.snd], .lower (.lit 1), "b.length", "", none⟩ do
    throw (IO.userError "missed guaranteed floor")
  for required in [
      atLeastTwo,
      {original with input := "a.alias"},
      {original with result := "b.alias"},
      {original with bound := .lower (.ref [.fst])},
      {original with path := [.fst]}] do
    if length.covers required then
      throw (IO.userError s!"accepted incompatible guarantee {repr required}")
  IO.println "Amount normalization, call substitution and replacement passed."
