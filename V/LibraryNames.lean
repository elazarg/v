import V.PoolSyntax

namespace V.Library

/-- Resolution in one library's scope. Each map fixes names outside its
    domain, including primitive types such as `loan` and `loan(array)`. -/
structure Names where
  typeName : String → String
  owner : String → String
  array : String → String

namespace Names

/-- Only signatures and constructor payloads use shapes as types.
    The leaves of a reorder pattern are local labels. -/
private def renameShape (names : Names) : OwnShape → OwnShape
  | .name name => .name (names.typeName name)
  | .pair left right => .pair (names.renameShape left) (names.renameShape right)

def renameType (names : Names) (decl : LinearType) : LinearType :=
  { decl with
    name := names.typeName decl.name
    cases := decl.cases.map fun (tag, payload) => (tag, names.renameShape payload) }

private def renameOwnStmt (names : Names) (stmt : OwnStmt) : OwnStmt :=
  match stmt with
  | .call mode fn args => .call mode (names.owner fn) args
  | .borrow fn args => .borrow (names.array fn) args
  | .borrowInto path fn args dest => .borrowInto path (names.array fn) args dest
  | .borrowThen path fn args dest yes no =>
    .borrowThen path (names.array fn) args dest
      (yes.map names.renameOwnStmt) (no.map names.renameOwnStmt)
  | .wrap name tag => .wrap (names.typeName name) tag
  | .branch test yes no => .branch test (yes.map names.renameOwnStmt) (no.map names.renameOwnStmt)
  | .scratch yes no => .scratch (yes.map names.renameOwnStmt) (no.map names.renameOwnStmt)
  | .focus side body => .focus side (body.map names.renameOwnStmt)
  | .cases side arms => .cases side (arms.map fun arm => (arm.1, arm.2.map names.renameOwnStmt))
  | .checkpoint .. | .save .. | .take .. | .word .. | .commit .. | .start | .advance ..
  | .owners .. | .reserve .. | .trim .. | .fill .. | .cancel | .reorder .. => stmt
decreasing_by
  all_goals decreasing_tactic
  have := List.sizeOf_lt_of_mem ‹arm ∈ arms›
  cases arm
  simp_all
  omega

def renameOwner (names : Names) (fn : OwnFn) : OwnFn :=
  { fn with
    name := names.owner fn.name
    input := names.renameShape fn.input
    output := names.renameShape fn.output
    body := fn.body.map names.renameOwnStmt }

private def renameIndexStmt (names : Names) (stmt : IndexStmt) : IndexStmt :=
  match stmt with
  | .call fn a args dest => .call (names.array fn) a args dest
  | .load .. | .store .. | .swap .. | .set .. => stmt

private def renamePath (names : Names) : PathStmt P N → PathStmt P N
  | .step stmt rest => .step (names.renameIndexStmt stmt) (names.renamePath rest)
  | .branch test yes no rest =>
    .branch test (names.renamePath yes) (names.renamePath no) (names.renamePath rest)
  | .probe name index yes no rest =>
    .probe name index (names.renamePath yes) (names.renamePath no) (names.renamePath rest)
  | .nested limit body rest => .nested limit (names.renamePath body) (names.renamePath rest)
  | stmt@.done | stmt@(.next ..) | stmt@.stop => stmt

private def renameArrayStmt (names : Names) (stmt : ArrayStmt) : ArrayStmt :=
  match stmt with
  | .call fn a args dest => .call (names.array fn) a args dest
  | .tryCall fn a args dest => .tryCall (names.array fn) a args dest
  | .forward fn a args => .forward (names.array fn) a args
  | .indexed cursor a d body => .indexed cursor a d (body.map names.renameIndexStmt)
  | .prefixes cursor a body fn => .prefixes cursor a (body.map names.renameIndexStmt) (names.array fn)
  | .bounded limit body => .bounded limit (names.renamePath body)
  | .descend cursor a body => .descend cursor a (names.renamePath body)
  | .ascend cursor a body => .ascend cursor a (names.renamePath body)
  | .atIndex cursor a offset hit miss =>
    .atIndex cursor a offset (names.renamePath hit) (names.renamePath miss)
  | .branch test yes no =>
    .branch test (yes.map names.renameArrayStmt) (no.map names.renameArrayStmt)
  | .ifLength a limit below full =>
    .ifLength a limit (below.map names.renameArrayStmt) (full.map names.renameArrayStmt)
  | .each item a body reverse limit => .each item a (body.map names.renameArrayStmt) reverse limit
  | .drain x left y right predicate item body =>
    .drain x left y right predicate item (body.map names.renameArrayStmt)
  | .guardEq .. | .reserve .. | .mac .. | .push .. | .set .. | .emit .. | .ret ..
  | .commit .. | .partition .. => stmt

def renameArray (names : Names) (fn : ArrayFn) : ArrayFn :=
  { fn with
    name := names.array fn.name
    source.calls := fn.source.calls.map fun (name, line) => (names.array name, line)
    contract := fn.contract.map fun c => { c with target := names.array c.target }
    body := fn.body.map names.renameArrayStmt }

/-- Check that linking renames exactly the references used by the loader
    and call summaries, including their order and call modes. -/
def renameReference (names : Names) : OwnReference → OwnReference
  | .owner mode fn => .owner mode (names.owner fn)
  | .array fn => .array (names.array fn)
  | .typeName name => .typeName (names.typeName name)

private theorem flatMap_congr {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g :=
  congrArg List.flatten (List.map_congr_left h)

private theorem references_rename (names : Names) (stmt : OwnStmt) :
    (names.renameOwnStmt stmt).references = stmt.references.map names.renameReference := by
  induction stmt using renameOwnStmt.induct <;>
    simp [renameOwnStmt, OwnStmt.references, renameReference, List.flatMap_map, List.map_flatMap]
  all_goals first | apply flatMap_congr | congr 1 <;> apply flatMap_congr
  all_goals try assumption
  rename_i ih
  exact fun arm h => flatMap_congr (ih arm h)

private theorem calls_renameIndexStmt (names : Names) (stmt : IndexStmt) :
    (names.renameIndexStmt stmt).calls = stmt.calls.map names.array := by
  cases stmt <;> rfl

private theorem calls_renamePath (names : Names) (stmt : PathStmt P N) :
    (names.renamePath stmt).calls = stmt.calls.map names.array := by
  induction stmt <;> simp_all [renamePath, PathStmt.calls, calls_renameIndexStmt]

private theorem calls_rename (names : Names) (stmt : ArrayStmt) :
    (names.renameArrayStmt stmt).calls = stmt.calls.map names.array := by
  induction stmt using renameArrayStmt.induct <;>
    simp [renameArrayStmt, ArrayStmt.calls, List.flatMap_map, List.map_flatMap,
      calls_renamePath, calls_renameIndexStmt]
  all_goals first | apply flatMap_congr | congr 1 <;> apply flatMap_congr
  all_goals assumption

theorem references_renameOwner (names : Names) (fn : OwnFn) :
    (names.renameOwner fn).body.flatMap OwnStmt.references =
      (fn.body.flatMap OwnStmt.references).map names.renameReference := by
  simp [renameOwner, List.flatMap_map, List.map_flatMap, references_rename]

theorem calls_renameArray (names : Names) (fn : ArrayFn) :
    (names.renameArray fn).calls = fn.calls.map names.array := by
  simp [renameArray, ArrayFn.calls, List.flatMap_map, List.map_flatMap, calls_rename,
    Option.toList_map, Function.comp_def]

end Names
end V.Library
