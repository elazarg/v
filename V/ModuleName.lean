namespace V.ModuleName

/-- Only the linker creates names in this namespace. Source identifiers
    never contain '#'. The ordinal belongs to a single linked program. -/
def qualify (ordinal : Nat) (name : String) := s!"#{ordinal}.{name}"

def isPrivate (name : String) := name.startsWith "#"

/-- For source coverage and diagnostics, alongside the defining file. -/
def spelling (name : String) :=
  if isPrivate name then (name.dropWhile (· != '.')).drop 1 |>.toString else name

end V.ModuleName
