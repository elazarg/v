import V2.ScalarParse

/-! Location data stays out of expression and owner types. Tokens from
the end of the file identify the start of a command even inside a nested
block or after removing leading imports. Strings cannot span lines. -/
namespace V2

structure Site where
  file : String := ""
  lines : Array Nat := #[]
  following : Nat := 0

def Site.ofText (file src : String) : Except String Site := do
  let mut out := #[]
  let mut n := 1
  for line in ((src.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n" do
    let ts ← (Scalar.lex line).mapError (fun msg => s!"{file}:{n}: {msg}")
    for _ in ts do out := out.push n
    n := n + 1
  return ⟨file,out,0⟩

def Site.nested (site : Site) (following : Nat) :=
  {site with following := site.following + following}

def Site.report (site : Site) (input : List String) (msg : String) : String :=
  if site.file.isEmpty || msg.startsWith (site.file ++ ":") then msg else
    let start := site.lines.size - (site.following + input.length)
    let n := site.lines[start]?.getD (site.lines.back?.getD 1)
    s!"{site.file}:{n}: {msg}"

/-- Diagnostic recovery only. No definition from the failing file is
returned to the caller after a parse error. -/
def nextDeclaration (input : List String) : List String := Id.run do
  let mut depth := 0
  let mut rest := input
  for tok in input do
    rest := rest.tail
    if tok == "{" then depth := depth + 1
    if tok == "}" then
      depth := depth - 1
      if depth == 0 then return rest
  return []

end V2
