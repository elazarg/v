import V.Proof.Export
import Lean.Meta.Tactic.AuxLemma
import Lean.Meta.Tactic.Simp.Main
import Lean.Elab.Tactic.Decide
import Lean.Meta.AppBuilder

/-!
# Reading back the cases of an exported procedure

Reduce the existing continuation transformer under symbolic arguments.
Keep the first eliminator on each path and read back its branches. The
result is a candidate Lean term. A separate kernel equality check is
required before using it, even for display.
-/
namespace V.Proof
open Lean Meta

private def head (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok v => return v
  | .error _ => throwError "kernel reduction failed while inspecting a V export"

private def natural (e : Expr) : MetaM Nat := do
  let some n := (← head e).rawNatLit? | throwError "expected a constant natural number"
  return n

private partial def chars (e : Expr) : MetaM (List Char) := withIncRecDepth do
  let v ← head e
  if v.isAppOf ``List.nil then return []
  unless v.isAppOf ``List.cons do throwError "expected a constant helper name"
  let c ← natural (mkApp (mkConst ``Char.toNat) v.appFn!.appArg!)
  return Char.ofNat c :: (← chars v.appArg!)

private def loanRef (source f : Expr) : MetaM Expr := do
  let key := mkApp (mkConst ``Loan.Func.name) f
  let name := String.ofList (← chars (mkApp (mkConst ``String.toList) key))
  return mkApp3 (mkConst ``Named.localLoan) source (mkStrLit name) (← mkEqRefl (mkConst ``true))

/-- Rebuild type arguments from their small denotations. Keeping the
original types would leave unevaluated elaborator calls in the equation. -/
private partial def valueType (e : Expr) : MetaM Expr := withIncRecDepth do
  let v ← head e
  if v.isAppOf ``Prod || v.isAppOf ``Sum then
    return mkApp2 v.getAppFn (← valueType v.appFn!.appArg!) (← valueType v.appArg!)
  if v.isAppOf ``BitVec then return mkApp v.getAppFn (mkRawNatLit (← natural v.appArg!))
  if v.isConst then return v
  throwError "unsupported V field type in case equation"

private def opaqueResult (e : Expr) : Bool :=
  e.isAppOf ``Named.editBuffer || e.isAppOf ``Store.write || e.isAppOf ``Store.trim ||
    e.isAppOf ``Store.push || e.isAppOf ``Pending.finish || e.isAppOf ``Pending.cancel

/-- Project through pair constructors without expanding the storage
operation producing their fields. In particular keep an edit's result
as a projection of the call so the loop stays symbolic. -/
private partial def project (e : Expr) : MetaM Expr := withIncRecDepth do
  let e := e.headBeta
  if e.isAppOfArity ``Scalar.Expr.eval 2 then
    return ← project (mkProj ``Prod 0 (mkAppN (mkConst ``Scalar.Expr.run) e.getAppArgs))
  if e.isAppOfArity ``Static.Edit.apply 4 then
    let edit ← head e.appFn!.appArg!
    if edit.isAppOf ``Static.Edit.mk then
      return ← project (mkApp edit.getAppArgs[2]! e.appArg!)
  let some (i, base) := (match e with
    | .proj ``Prod i base => some (i, base)
    | _ => if e.isAppOfArity ``Prod.fst 3 then some (0,e.appArg!)
      else if e.isAppOfArity ``Prod.snd 3 then some (1,e.appArg!)
      else none) | return e
  let base ← project base
  if opaqueResult base then return mkProj ``Prod i base
  let v ← head base
  if v.isAppOf ``Prod.mk then return ← project v.getAppArgs[i+2]!
  return mkProj ``Prod i v

private def unsupported (v : Expr) : MetaM α :=
  throwError "cannot expose the V operation at '{v.getAppFn.constName?.getD `projection}' as a case equation. Prove an explicit equation with kernel_rfl"

/-- A case split can return a value (distribution of a sum over a
context) or a proposition (the obligations on the two paths). -/
private def readSplit (v result : Expr) (armValue decision : Expr → MetaM Expr) : MetaM Expr := do
  let a := v.getAppArgs
  let l ← valueType a[0]!
  let r ← valueType a[1]!
  let arm (ty : Expr) (name : Name) (f : Expr) := withLocalDeclD name ty fun x => do
    mkLambdaFVars #[x] (← armValue (mkApp f x))
  return mkApp6 (mkConst ``Sum.elim [0,0,1]) l r result
    (← arm l `left a[3]!) (← arm r `right a[4]!) (← decision a[5]!)

private partial def value (source : Expr) (e : Expr) : MetaM Expr := withIncRecDepth do
  let read := value source
  let p ← project e
  if p.isFVar || p.isLit then return p
  if let .proj ``Prod i x := p then return mkProj ``Prod i (← read x)
  if p.isAppOf ``Scalar.Bin.eval || p.isAppOf ``Scalar.Un.eval then
    let args := p.getAppArgs
    let op ← head args[0]!
    return mkAppN (mkApp p.getAppFn op) (← (args.extract 1 args.size).mapM read)
  if p.isAppOfArity ``ite 5 then
    let a := p.getAppArgs
    return ← mkAppM ``ite #[← read a[1]!, ← read a[3]!, ← read a[4]!]
  if p.isAppOf ``LE.le || p.isAppOf ``Eq || p.isAppOf ``Min.min || p.isAppOf ``HAdd.hAdd then
    return ← mkAppM p.getAppFn.constName! #[← read p.appFn!.appArg!, ← read p.appArg!]
  if p.isAppOfArity ``List.length 2 then return ← mkAppM ``List.length #[← read p.appArg!]
  if p.isAppOfArity ``BitVec.toNat 2 then
    let n ← head p
    if n.isRawNatLit then return n
    return ← mkAppM ``BitVec.toNat #[← read p.appArg!]
  if p.isAppOfArity ``Named.editBuffer 4 then
    let a := p.getAppArgs
    return mkApp4 p.getAppFn (← loanRef source a[0]!) (← read a[1]!) (← read a[2]!) (← read a[3]!)
  if p.isAppOfArity ``Store.write 2 then
    let body ← head p.appArg!
    let writer ← withLocalDeclD `index (mkConst ``Nat) fun i => do
      mkLambdaFVars #[i] (← read (mkApp body i))
    return mkApp2 p.getAppFn (← read p.appFn!.appArg!) writer
  if opaqueResult p || p.isAppOf ``Buffer.reserve || p.isAppOf ``Named.peekLast ||
      p.isAppOf ``Buffer.data || p.isAppOf ``Buffer.spare || p.isAppOf ``Pending.width then
    return mkAppN p.getAppFn (← p.getAppArgs.mapM read)
  let v ← head p
  if v.isConstOf ``PUnit.unit then return mkConst ``Unit.unit
  if v.isFVar || v.isLit then return v
  if v.isAppOfArity ``Sum.rec 6 then
    return ← readSplit v (← valueType (← inferType v)) read read
  if let .proj n i x := v then
    let obj ← read x
    if n != ``Prod then
      if let some info := getStructureInfo? (← getEnv) n then
        if let some field := info.fieldNames[i]? then return ← mkProjection obj field
    return mkProj n i obj
  if v.isAppOf ``BitVec.ofFin then
    let width := mkRawNatLit (← natural v.appFn!.appArg!)
    let n ← head (mkApp2 (mkConst ``BitVec.toNat) width v)
    if n.isRawNatLit then return mkApp2 (mkConst ``BitVec.ofNat) width n
    if v.appArg!.isAppOf ``Fin.Internal.ofNat then
      return mkApp2 (mkConst ``BitVec.ofNat) width (← read v.appArg!.appArg!)
    unsupported v
  if v.isAppOf ``Store.Saved.mk then return mkApp v.getAppFn (← read v.appArg!)
  if v.isAppOf ``List.cons || v.isAppOf ``List.nil then
    let args := v.getAppArgs
    return mkAppN (mkApp v.getAppFn args[0]!) (← (args.extract 1 args.size).mapM read)
  if v.isAppOf ``Prod.mk || v.isAppOf ``Sum.inl || v.isAppOf ``Sum.inr then
    let a := v.getAppArgs
    let ctor := mkApp2 v.getAppFn (← valueType a[0]!) (← valueType a[1]!)
    return mkAppN ctor (← (a.extract 2 a.size).mapM read)
  unsupported v

private partial def branches (source post : Expr) (e : Expr) : MetaM Expr := withIncRecDepth do
  let v ← head e
  if v.isAppOfArity ``Sum.rec 6 then
    return ← readSplit v (mkSort .zero) (branches source post) (value source)
  if v.isApp && v.appFn! == post then return mkApp post (← value source v.appArg!)
  unsupported v

/-- Open each named input once. In particular the terminal unit in a
V layout never becomes a premise for the proof author. -/
private partial def withInputs (fields : Expr) (args : Array Expr)
    (k : Array Expr → Expr → MetaM Expr) : MetaM Expr := withIncRecDepth do
  let v ← head fields
  if v.isAppOf ``List.nil then
    return ← k args (mkConst ``Unit.unit)
  unless v.isAppOf ``List.cons do throwError "expected a closed V input layout"
  let field ← head v.appFn!.appArg!
  let key := mkApp (mkConst ``String.toList) field.appFn!.appArg!
  let name := String.ofList (← chars key)
  let ty ← valueType (mkApp (mkConst ``Static.Kind.denote) field.appArg!)
  withLocalDeclD (.mkSimple name) ty fun x =>
    withInputs v.appArg! (args.push x) fun xs tail => do
      k xs (← mkAppM ``Prod.mk #[x,tail])

/-- A check may carry the entire context in each arm. Push its
continuation inside the decision to expose the original variables. -/
private theorem elim_if {α β : Type} (yes : α → Prop) (no : β → Prop)
    (cond : Prop) [Decidable cond] (x y : Sum α β) :
    Sum.elim yes no (if cond then x else y) =
      (if cond then Sum.elim yes no x else Sum.elim yes no y) := by
  split <;> rfl

/-- Commuting a continuation through distribution lets a match on an
input sum show the two arms directly. -/
private theorem elim_elim {α β γ δ : Type} (yes : γ → Prop) (no : δ → Prop)
    (left : α → Sum γ δ) (right : β → Sum γ δ) (x : Sum α β) :
    Sum.elim yes no (Sum.elim left right x) =
      Sum.elim (fun a => Sum.elim yes no (left a)) (fun b => Sum.elim yes no (right b)) x := by
  cases x <;> rfl

private def simplifyCases (e : Expr) : MetaM Simp.Result := do
  let mut rules : SimpTheorems := {}
  for name in [``elim_if, ``elim_elim, ``Sum.elim_inl, ``Sum.elim_inr] do
    rules ← rules.addConst name
  let ctx ← Simp.mkContext (simpTheorems := #[rules])
  return (← simp e ctx).1

/-- The generated theorem is closed and kernel checked, even for
interactive display. Only explicit simplification rules go beyond
reflexivity on the reduced continuation transformer. -/
def caseLemma (f : Expr) : MetaM Expr := do
  if f.hasFVar || f.hasMVar then throwError "expected a closed V export"
  let ty ← whnf (← inferType f)
  unless ty.isAppOfArity ``Named.Export 4 do throwError "expected a V procedure export"
  let source := ty.getAppArgs[0]!
  let params := ty.getAppArgs[2]!
  let casesFn ← mkAppM ``Named.Export.casesOf #[f]
  let out ← mkAppM ``Named.Signature.Output #[← mkAppM ``Named.Export.api #[f]]
  let postTy ← mkArrow out (mkSort .zero)
  withInputs params #[] fun xs input =>
    withLocalDeclD `free (mkConst ``Nat) fun free =>
      withLocalDeclD `post postTy fun post => do
        let lhs := mkApp3 casesFn input free post
        let rhs ← simplifyCases (← branches source post lhs)
        let args := xs.push free |>.push post
        let statement ← mkForallFVars args (← mkEq lhs rhs.expr)
        let proof ← mkLambdaFVars args (← rhs.getProof)
        let decl ← withOptions (Elab.async.set · false) do mkAuxLemma [] statement proof
        return mkConst decl

end V.Proof
