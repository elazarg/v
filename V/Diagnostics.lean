namespace V

/-- Continue a declaration pass in the last successfully checked scope.
    Skip transitive dependents of a failed declaration. Never return a
    partial table, even if later declarations pass. -/
def checkDeclarations (initial : σ) (decls : List α) (name : α → String)
    (depends : α → List String → Bool) (check : σ → α → Except String σ)
    (onFailure : σ → List String → List String := fun _ _ => []) : Except String σ := do
  let mut scope := initial
  let mut errors := #[]
  let mut blocked := []
  for decl in decls do
    if !blocked.isEmpty && depends decl blocked then
      blocked := name decl :: blocked
      continue
    match check scope decl with
    | .ok next => scope := next
    | .error msg =>
      blocked := name decl :: blocked
      errors := errors.push msg
      if errors.size ≥ 8 then break
  unless errors.isEmpty do
    let more := onFailure scope blocked
    throw (String.intercalate "\n" (errors.toList ++ more))
  return scope

/-- Give each top-level error its own source prefix. Indented lines
    describe the error just above them. -/
def sourceError (path message : String) : String :=
  String.intercalate "\n" <| (message.splitOn "\n").map fun line =>
    if line.startsWith "line " then s!"{path}:{line.drop 5}"
    else if line.startsWith "  at line " then s!"  at {path}:{line.drop 10}"
    else if line.startsWith " " || line.isEmpty then line
    else s!"{path}: {line}"

end V
