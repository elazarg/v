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
  .pair (.atom (.ref [.snd,.fst] 0 2) []) (.words (.atom (.ref [.snd,.snd] 1 0) []) none)

private def spare : Clause := ⟨[.fst], .lower (.ref [.fst] 1 0), "b.spare", "a.spare", none⟩
private def length : Clause := ⟨[.snd], .lower (.ref [.snd] 0 1), "b.length", "a.length", none⟩

example : publish .buffer [spare, length] input =
    [.pair (.atom (.ref [.snd,.fst] 0 1) []) (.words (.atom (.ref [.snd,.snd] 1 1) []) none)] := by
  decide +kernel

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

-- These arguments may refer to the same caller observation after substitution.
-- Only the right exit promises a length between them.
private def exits (lo hi : Term) : List Mark :=
  publish (.sum .saved .buffer)
    [⟨[.inr,.snd], .lower (.ref [.fst]), "r.right.length", "x", none⟩,
     ⟨[.inr,.snd], .upper (.ref [.snd]), "r.right.length", "y", none⟩]
    (.pair (.known lo) (.known hi))

example : exits (.ref [] 0 1) (.ref []) = [.inl (.atom (.lit 0) [])] := by decide +kernel
example : (exits (.ref []) (.ref [])).length = 2 := by decide +kernel

-- The floor alone cannot rule out crossing bounds or independent inputs.
-- Saturating subtraction even permits x ≤ x - 1 at x = 0.
example : (exits (.ref [] 2 1) (.ref [])).length = 2 := by decide +kernel
example : (exits (.ref [.fst] 0 1) (.ref [.snd])).length = 2 := by decide +kernel
example : (exits (.ref []) (.ref [] 1 0)).length = 2 := by decide +kernel

-- Below the limit, normalization preserves the full conjunction.
example (xs : List Term) (root : Tree) (n : Nat) (room : (Upper.cap xs).length < Upper.limit) :
    (∀ t ∈ Upper.cap xs, n ≤ t.eval root) ↔ (∀ t ∈ xs, n ≤ t.eval root) := by
  constructor
  · intro h t mem
    obtain ⟨u, hu, le⟩ := Upper.covers_cap room mem
    exact Nat.le_trans (h u hu) (Term.le_sound le root)
  · exact fun h t mem => h t (Upper.mem_cap mem)

private def checkUppers : IO Unit := do
  -- The two ceilings on the first field cross. Keep both.
  let independent : List Term := [.ref [.fst], .ref [.snd], .ref [.fst] 3 1, .lit 2]
  unless Upper.cap (independent.reverse ++ independent ++
      [.ref [.fst] 0 1, .ref [.snd] 0 4, .lit 3]) == independent do
    throw (IO.userError "lost independent ceilings")

  -- Distinct input paths can refer to the same observation after a call.
  let pair := Mark.pair (.known (.ref [])) (.known (.ref [] 0 1))
  unless Post.upperBounds pair [.snd]
      [ceiling 0, {original with bound := .upper (.ref [.fst])}] == [.ref []] do
    throw (IO.userError "kept a redundant ceiling after substitution")

  let crowded := Mark.atom (.lit 0) (List.replicate Upper.limit (.lit 3) ++ [.lit 1])
  unless Post.upperCandidates crowded [.ref []] == [.lit 1] do
    throw (IO.userError "truncated a stronger bound behind repeated clauses")

  -- Repeated substitution through an identity must be insensitive to
  -- redundant promises. The raw Cartesian product used to overflow at four.
  let extra := [0, 1, 3, 7, 20].map ceiling
  for cs in [[ceiling 0], extra, extra.reverse, extra ++ extra] do
    let mut arg := Mark.pair .unknown (.words (.known (.ref [.snd])) none)
    for _ in [:16] do
      let [out] := publish .buffer (original :: cs) arg
        | throw (IO.userError "expected a single returned buffer")
      unless Post.proves out original && Post.proves out (ceiling 0) do
        throw (IO.userError "lost length equality across identity calls")
      arg := out

  -- Increasing the floor and decreasing the net change makes every
  -- member incomparable. Widen only after removing consequences.
  let xs := (List.range (Upper.limit + 1)).map fun n => Term.ref [] (2*n) n
  let kept := Upper.cap xs.reverse
  unless kept == xs.take Upper.limit && Upper.cap (xs ++ xs) == kept &&
      Upper.cap kept == kept && Upper.cap (xs ++ [.lit 0]) == [.lit 0] do
    throw (IO.userError "unstable upper bounds at the limit")

def main : IO Unit := do
  checkUppers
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
