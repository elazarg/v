import V.Proof

/-! A data proof needs a callable interface. Both altered libraries
elaborate, but neither can supply the required Lean object. -/
namespace V.Library.Interfaces
open Named Static Modules.Replacement

def hidden := "export Stack, Secret, stackPop;
linear Stack = array sequence items = contents;
linear Secret = array;
proc stackPop(Secret s, saved item) returns ((Secret | Secret) s, saved item) {
  open s;
  if pop top = s {
    set item = top;
    seal s as Secret;
    left s Secret;
  } else { seal s as Secret; right s Secret; }
}"

def changed := vproc "stackPop" from hidden
abbrev stack := Kind.sealed "Stack" .buffer

theorem wrong_owner :
    ¬ Nonempty (Export hidden "stackPop" [("s", stack), ("item", .saved)]
      [("s", .sum stack stack), ("item", .saved)]) := by
  rintro ⟨p⟩
  have bad : changed.provider.params ≠ [("s", stack), ("item", .saved)] := by decide +kernel
  exact bad p.layout_eq.1

def extra := "export mergeSorted;
stream mergeSorted(mut array dst, array a, array b, word unused) steps infer {
  for x in a, y in b prefer x <= y as item { emit dst item; }
}"

def altered : StreamExport extra ⟨"mergeSorted", 2, 1, false⟩ where
  found := by decide +kernel
  matchesSig := by decide +kernel

theorem extra_word :
    ¬ Nonempty (StreamExport extra ⟨"mergeSorted", 2, 0, false⟩) := by
  rintro ⟨f⟩
  have bad : signatureStream altered.provider ≠ ⟨"mergeSorted", 2, 0, false⟩ := by decide +kernel
  exact bad f.matchesSig

end V.Library.Interfaces
