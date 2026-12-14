import V.Parser.Cost

namespace V.Parser

private def parseContract (tokens : List Token) : Except String (Contract × List Token) := do
  match tokens with
  | ⟨.word "infer", _⟩ :: rest => return (.infer, rest)
  | ⟨.word "exact", _⟩ :: rest => parseContractCost .exact .exactCases rest
  | ⟨.word "at_most", _⟩ :: rest => parseContractCost .atMost .atMostCases rest
  | _ => expected "'infer', 'exact', or 'at_most'" tokens

private def parseFrames (tokens : List Token) : Except String (Option Nat × List Token) :=
  match tokens with
  | ⟨.word "frames", _⟩ :: ⟨.number frames, _⟩ :: rest => .ok (some frames, rest)
  | ⟨.word "frames", _⟩ :: rest => expected "a natural number after 'frames'" rest
  | _ => .ok (none, tokens)

private def parseSpent (tokens : List Token) : Except String (Option (Cost × Cost) × List Token) := do
  match tokens with
  | ⟨.word "spent", _⟩ :: rest =>
    let rest ← expect (.word "ifzero") rest
    let (costs, rest) ← parseCostCases rest
    return (some costs, rest)
  | _ => return (none, tokens)

mutual
  private partial def parseBlock (tokens : List Token) : Except String (Cmd × List Token) :=
    parseSequence "block" parseCommand .skip .seq tokens

  private partial def parseCommand (tokens : List Token) : Except String (Cmd × List Token) := do
    match tokens with
    | ⟨.word "inc", _⟩ :: rest => return (.inc, ← expect (.symbol ';') rest)
    | ⟨.word "dec", _⟩ :: rest => return (.dec, ← expect (.symbol ';') rest)
    | ⟨.word "call", _⟩ :: rest =>
      let (name, remaining) ← parseName rest
      return (.call name, ← expect (.symbol ';') remaining)
    | ⟨.word "repeat", _⟩ :: rest =>
      let remaining ← expect (.word "n") rest
      let remaining ← expect (.symbol '{') remaining
      let (body, remaining) ← parseBlock remaining
      return (.repeatN body, remaining)
    | ⟨.word "ifzero", _⟩ :: rest =>
      let rest ← expect (.symbol '{') rest
      let (zero, rest) ← parseBlock rest
      let rest ← expect (.word "else") rest
      let rest ← expect (.symbol '{') rest
      let (positive, rest) ← parseBlock rest
      return (.ifZero zero positive, rest)
    | _ => expected "'inc', 'dec', 'call', 'repeat', 'ifzero', or '}'" tokens
end

def parseDecl (tokens : List Token) : Except String (Decl × List Token) := do
  let rest ← expect (.word "fn") tokens
  let (name, rest) ← parseName rest
  let rest ← expect (.symbol '(') rest
  let rest ← expect (.word "n") rest
  let rest ← expect (.symbol ')') rest
  let rest ← expect (.word "steps") rest
  let (contract, rest) ← parseContract rest
  let (frames, rest) ← parseFrames rest
  let (spent, rest) ← parseSpent rest
  let rest ← expect (.symbol '{') rest
  let (body, rest) ← parseBlock rest
  return ({ name, contract, body, frames, spent }, rest)

end V.Parser
