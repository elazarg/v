import V.Proof.Normalize
import V.Proof.Open
import Lean.Meta.Tactic.AuxLemma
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

/-- Project through pair constructors without expanding the storage
operation producing their fields. In particular keep an edit's result
as a projection of the call so the loop stays symbolic. -/
private partial def project (e : Expr) : MetaM Expr := withIncRecDepth do
  let e := e.headBeta
  -- Preserve the push before reducing its internal capacity test.
  if e.isAppOfArity ``Store.sem 5 then
    let a := e.getAppArgs
    let op ← head a[2]!
    if op.isConstOf ``Store.Op.pushWord then
      return mkApp2 (mkConst ``Store.push) (mkProj ``Prod 0 a[3]!) (mkProj ``Prod 1 a[3]!)
    if op.isAppOfArity ``Store.Op.push 1 then
      return mkApp2 (mkConst ``Store.push) a[3]! op.appArg!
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
  -- Use the same projection constants as Lean source. Arithmetic tactics
  -- may otherwise treat a kernel projection and its field as distinct atoms.
  if let .proj ``Prod i x := p then
    return ← mkAppM (if i == 0 then ``Prod.fst else ``Prod.snd) #[← read x]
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

/-- Keep the callee visible in open equations. The key only suggests a
binding. The kernel checks its entire signature and selected execution. -/
private structure Calls where
  env : Expr
  exports : List (String × Expr)

private partial def branches (source post : Expr) (calls : Option Calls) (e : Expr) :
    MetaM Expr := withIncRecDepth do
  let v ← head e
  let recur := branches source post calls
  if v.isAppOfArity ``Sum.rec 6 then
    return ← readSplit v (mkSort .zero) recur (value source)
  if v.isApp && v.appFn! == post then return mkApp post (← value source v.appArg!)
  if let some table := calls then
    if v.isAppOfArity ``Named.Call 5 then
      let a := v.getAppArgs
      let key := mkApp (mkConst ``Named.Signature.key) a[0]!
      let name := String.ofList (← chars (mkApp (mkConst ``String.toList) key))
      let some f := table.exports.lookup name | throwError "missing V export for call to '{name}'"
      let call ← mkAppM ``Named.Export.call #[f, table.env, ← value source a[2]!]
      let out ← mkAppM ``Named.Signature.Output #[← mkAppM ``Named.Export.api #[f]]
      let ty ← mkAppM ``Prod #[← valueType out, mkConst ``Usage]
      let next ← withLocalDeclD (Name.mkSimple name) ty fun r => do
        mkLambdaFVars #[r] (← recur (mkApp a[4]! r))
      return mkApp call next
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

private def exportArgs (f : Expr) : MetaM (Array Expr) := do
  if f.hasFVar || f.hasMVar then throwError "expected a closed V export"
  let ty ← whnf (← inferType f)
  unless ty.isAppOfArity ``Named.Export 4 do throwError "expected a V procedure export"
  return ty.getAppArgs

private def withCalls (f : Expr) (imports : Option (Array Expr))
    (k : Expr → Option Calls → MetaM Expr) : MetaM Expr := do
  let some gs := imports | return ← k (← mkAppM ``Named.Export.casesOf #[f]) none
  let mut exports := []
  for g in gs do
    let key := (← exportArgs g)[1]!
    let name := String.ofList (← chars (mkApp (mkConst ``String.toList) key))
    if (exports.lookup name).isSome then throwError "duplicate V export for call to '{name}'"
    exports := (name,g) :: exports
  let body ← mkAppM ``Named.Export.body #[f]
  withLocalDeclD `env (mkConst ``Static.Providers) fun env => do
    k (← mkAppM ``Named.OpenBody.casesOf #[body,env]) (some ⟨env, exports⟩)

/-- The generated theorem is closed and kernel checked, even for
interactive display. Only explicit simplification rules go beyond
reflexivity on the reduced continuation transformer. -/
def caseLemma (f : Expr) (imports : Option (Array Expr) := none) : MetaM Expr := do
  let ty ← exportArgs f
  let source := ty[0]!
  let params := ty[2]!
  let out ← mkAppM ``Named.Signature.Output #[← mkAppM ``Named.Export.api #[f]]
  let postTy ← mkArrow out (mkSort .zero)
  withCalls f imports fun casesFn calls =>
    withInputs params (calls.toArray.map (·.env)) fun xs input =>
      withLocalDeclD `free (mkConst ``Nat) fun free =>
        withLocalDeclD `post postTy fun post => do
          let lhs := mkApp3 casesFn input free post
          let raw ← branches source post calls lhs
          let rhs : Simp.Result ← if calls.isSome then pure {expr := raw} else simplifyCases raw
          let args := xs.push free |>.push post
          let body ← shareResults post rhs.expr
          let statement ← mkForallFVars args (← mkEq lhs body)
          let proof ← mkLambdaFVars args (← rhs.getProof)
          let decl ← withOptions (Elab.async.set · false) do mkAuxLemma [] statement proof
          return mkConst decl

end V.Proof
