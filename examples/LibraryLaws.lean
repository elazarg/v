import Proofs
import V.Public

/-!
Read the ordinary V declarations beside the checked Lean laws.
Run `lake build Proofs` then `lake env lean examples/LibraryLaws.lean`.
Use #print on any referenced definition to follow its meaning.
-/
open V V.Library

#eval IO.println "The bill uses s for input size. The law receives the free cells at call entry."
#eval IO.println "=== V procedures in lib/stack.vlib ==="
#eval IO.println (Modules.PublicDecl.proc Stack.push.api |>.render false)
#eval IO.println (Modules.PublicDecl.proc Stack.pop.api |>.render false)
#eval IO.println "=== Lean laws on the public Stack.items sequence ==="
#check Stack.push
#check Stack.pop
#check Stack.items
#print Stack.Push
#print Stack.pushLaw
#check Stack.push_certified
#print Stack.Pop
#print Stack.law
#check Stack.certified
#check Stack.lifo
#check Stack.push_pop
#print axioms Stack.push_pop

#eval IO.println "\n=== V procedure in lib/insert.vlib ==="
#eval IO.println (Modules.PublicDecl.proc Insert.api |>.render false)
#eval IO.println "=== Lean insertion law and substitution ==="
#print Buffer.required
#print Insert.outcome
#print Insert.law
#check Insert.certified
#print Insert.Client.promise
#eval IO.println "The first V-compatible binding must also satisfy the client’s Lean law."
#check Insert.Client.link
#eval IO.println "Append-only passes ordinary replacement. Inserting 4 into [1,6] violates the law."
#check Insert.Control.accepted
#check Insert.Control.witness
#check Insert.Control.rejected
#check Insert.Control.rejected_first
#print axioms Insert.certified

#eval IO.println "\n=== V stream in lib/merge.vlib ==="
#eval IO.println (((Named.embeddedLibrary Merge.source).map (·.describe false)).getD "unavailable")
#eval IO.println "=== Lean results for one pass ==="
#eval IO.println "Ordinary stream replacement checks the call signature and bounds only."
#check Merge.stream
#print Merge.merge
#print Merge.before
#check Merge.exact_output
#check Merge.preserves
#check Merge.sorted
#print axioms Merge.sorted
