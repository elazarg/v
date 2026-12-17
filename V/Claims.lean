import V.Provider
import V.Verify

/-!
# Checked, source-level client promises

A header gives a minimum cell count and fixes the available steps and
frames. An optional list of arrays describes the complete drop history.
The same verification rule applies after any relink.
-/
namespace V.Named
open Static Store
open Scalar.Parse (Parser pop accept expect amount)

structure Claim where
  budget : Budget
  drops : Option (List (List Word))

def Claim.goal (c : Claim) : Verify.Goal :=
  ⟨c.budget.steps, c.budget.frames, c.drops.elim .any .exact⟩

def Claim.check (c : Claim) (p : Program) (fuel : Nat) :=
  Verify.sweep p.code c.goal c.budget.cells fuel

theorem Claim.sound {c : Claim} {p : Program} {fuel stable : Nat}
    (ok : c.check p fuel = .ok stable) (cells : Nat) (room : c.budget.cells ≤ cells) :
    let b := {c.budget with cells := cells}
    let r := p.code.run sem () cells
    let final := r.2.remaining b
    p.code.admit sem () b = some r ∧ c.goal.accepts (Store.drops p.code cells) = true ∧
      final.cells = cells ∧ final.frames = c.budget.frames ∧ final.steps ≤ c.budget.steps ∧
      (final.steps : Int) + r.2.steps.net = c.budget.steps := by
  have h := Verify.sweep_sound ok cells room
  exact ⟨h.1,h.2,p.settled _ _ h.1⟩

private def output : Parser (List Word) := do
  expect "["
  if ← accept "]" then return []
  let mut rev := []
  for _ in [:16384] do
    let n ← pop
    let some w := Scalar.word? n | throw s!"expected 32-bit word, found '{n}'"
    rev := w :: rev
    if ← accept "]" then return rev.reverse
    expect ","
  throw "too many output words"

private def outputs : Parser (List (List Word)) := do
  expect "("
  if ← accept ")" then return []
  let mut rev := []
  for _ in [:512] do
    rev := (← output) :: rev
    if ← accept ")" then return rev.reverse
    expect ","
  throw "too many output arrays"

private def header : Parser (Option Claim) := do
  unless ← accept "steps" do return none
  let steps ← amount
  expect "cells"
  let cells ← amount
  if ← accept "slots" then expect "0"
  expect "frames"
  let frames ← amount
  let expected ← if ← accept "delivers" then pure (some (← outputs)) else pure none
  return some ⟨⟨steps,cells,frames⟩,expected⟩

def headerAndBody (tokens : Tokens) : Except String (Option Claim × Tokens) := do
  let (claim,body) ← header.run tokens
  if let "{" :: "draw" :: grant :: ";" :: rest := body then
    let some c := claim | throw "draw requires a pool budget"
    if grant.length > 20 then throw "draw exceeds pool steps"
    let some n := decimal? grant (separators := true) | throw "expected a numeric draw"
    if n > c.budget.steps then throw "draw exceeds pool steps"
    return (some { c with budget.steps := n }, "{"::rest)
  return (claim,body)

end V.Named
