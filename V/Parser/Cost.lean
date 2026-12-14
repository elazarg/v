import V.Syntax
import V.Parser.Tokens

namespace V.Parser

mutual
  partial def parseCost (tokens : List Token) : Except String (Cost × List Token) := do
    let (first, rest) ← parseProduct tokens
    parseChain (fun c => if c == '+' then some .add else none) parseProduct first rest

  private partial def parseProduct (tokens : List Token) : Except String (Cost × List Token) := do
    let (first, rest) ← parseAtom tokens
    parseChain (fun c => if c == '*' then some .mul else none) parseAtom first rest

  private partial def parseAtom (tokens : List Token) : Except String (Cost × List Token) := do
    match tokens with
    | ⟨.number value, _⟩ :: rest => return (.lit value, rest)
    | ⟨.word "n", _⟩ :: rest => return (.param, rest)
    | ⟨.word "bits", _⟩ :: rest =>
      let rest ← expect (.symbol '(') rest
      let rest ← expect (.word "n") rest
      match rest with
      | ⟨.symbol '+', _⟩ :: rest =>
        let (offset, rest) ← parseNat rest "a natural number offset for bits"
        return (.bits offset, ← expect (.symbol ')') rest)
      | _ => return (.bits 0, ← expect (.symbol ')') rest)
    | ⟨.symbol '(', _⟩ :: rest =>
      let (cost, remaining) ← parseCost rest
      return (cost, ← expect (.symbol ')') remaining)
    | _ => expected "a natural number, 'n', 'bits(n)', or '('" tokens
end

def parseCostCases (tokens : List Token) : Except String ((Cost × Cost) × List Token) := do
  let rest ← expect (.symbol '(') tokens
  let (zero, rest) ← parseCost rest
  let rest ← expect (.symbol ',') rest
  let (positive, rest) ← parseCost rest
  return ((zero, positive), ← expect (.symbol ')') rest)

def parseContractCost (single : Cost → Contract) (cases : Cost → Cost → Contract)
    (tokens : List Token) : Except String (Contract × List Token) := do
  match tokens with
  | ⟨.word "ifzero", _⟩ :: rest =>
    let ((zero, positive), rest) ← parseCostCases rest
    return (cases zero positive, rest)
  | _ =>
    let (cost, rest) ← parseCost tokens
    return (single cost, rest)

end V.Parser
