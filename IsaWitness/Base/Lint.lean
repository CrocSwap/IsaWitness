/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
/-
D643 (C7): the `#isaw_lint` transparency lint, moved verbatim out of Base.Interface.FormSchema
(a lint is tooling, not vocabulary). Private to Base; where Forms runs it follows D630.
-/
module
public import IsaWitness.Base.Interface.FormSchema
public meta import Lean

@[expose] public noncomputable section

namespace IsaWitness.Std

/-! ## Lint: transparent program functions

Soundness does not depend on this lint: the step theorem is an equality with the model, so a program
function that hid a model run would still have to produce the model's exact result. The lint keeps
specifications transparent. `#isaw_lint spec` walks every definition the spec reaches (definition
bodies, the constructor types of inductive types it uses, and the inductive types behind recursors
and constructors). It rejects any model function with a monadic result type, and any use of choice
in data (`Classical.choice`, `Classical.choose`, `Classical.indefiniteDescription`,
`Classical.epsilon`). Theorems and proof arguments are skipped; this module's own vocabulary is
trusted. -/

open Lean Meta Elab Command in
private meta def isawMonadicHeads : List Name :=
  [`ArmFull.SailM, `Sail.ConcurrencyInterfaceV1.PreSailM, `EStateM, `ExceptT, `StateT, `StateM, `IO,
      `ReaderT]

open Lean in
private meta def isawChoice : List Name :=
  [`Classical.choice, `Classical.choose, `Classical.indefiniteDescription, `Classical.epsilon]

open Lean Meta in
private meta partial def isawReturnsMonadic (t : Expr) : MetaM Bool :=
  forallTelescope t fun _ b => do
    let hd (e : Expr) : Bool := match e.getAppFn.constName? with
      | some h => isawMonadicHeads.contains h
      | none => false
    let b ← instantiateMVars b
    if hd b then return true
    let b' ← whnfR b
    if hd b' then return true
    if b'.isForall then isawReturnsMonadic b' else return false

open Lean Meta in
/-- Constants of `e`, not descending into subterms that are proofs. -/
private meta partial def isawDataConstants (e : Expr) : MetaM (Array Name) := do
  let rec go (e : Expr) (acc : Array Name) : MetaM (Array Name) := do
    match e with
    | .const c _ => return acc.push c
    | .app f a =>
      let acc ← go f acc
      if (← try isProof a catch _ => pure false) then return acc else go a acc
    | .lam n t b bi | .forallE n t b bi =>
      let acc ← go t acc
      withLocalDecl n bi t fun x => go (b.instantiate1 x) acc
    | .letE _ t v b _ => do
      let acc ← go t acc
      let acc ← go v acc
      go (b.instantiate1 v) acc
    | .mdata _ b => go b acc
    | .proj _ _ b => go b acc
    | _ => return acc
  go e #[]

open Lean in
private meta def isawModuleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

open Lean in
private meta def isawIsModel (env : Environment) (c : Name) : Bool :=
  match isawModuleOf env c with
  | some m => (`ArmFull).isPrefixOf m || (`Sail).isPrefixOf m
  | none => false

open Lean in
private meta def isawTrusted (env : Environment) (c : Name) : Bool :=
  match isawModuleOf env c with
  | some m =>
    -- an H6 split keeps a trusted module trusted: `X.Defs` counts as `X`
    let m := match m with | .str p "Defs" => p | _ => m
    m == `IsaWitness.Std.Base.Schema || m == `IsaWitness.Std.Base.Memory.Call || m ==
        `IsaWitness.Std.Base.Features ||
      m == `IsaWitness.Std.Base.Inventory || (`Init).isPrefixOf m || (`Lean).isPrefixOf m ||
          (`Std).isPrefixOf m
  | none => false

open Lean Meta in
/-- The transparency check behind `#isaw_lint`. Walks everything the declaration `n` reaches: its
value (head constant included), the bodies of definitions, the constructor types of inductive types,
and the inductive types behind constructors and recursors. Opaque bodies are walked. Returns the
offending constants: model functions with a monadic result type, uses of choice in data, and reached
axioms, unsafe constants and `partial` definitions (whose bodies cannot be checked). Theorems,
proofs and this module's own vocabulary are not walked. -/
meta def checkFormSpecTransparency (n : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some spec := env.find? n | throwError "unknown {n}"
  let some v := spec.value? (allowOpaque := true) | throwError "{n} has no value"
  let mut todo : Array Name ← isawDataConstants (← instantiateMVars v)
  let mut seen : NameSet := {}
  let mut bad : Array Name := #[]
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if isawChoice.contains c then bad := bad.push c; continue
    let some ci := env.find? c | continue
    if isawTrusted env c then continue
    if isawIsModel env c then
      if ← isawReturnsMonadic ci.type then bad := bad.push c
      continue
    match ci with
    | .thmInfo _ => continue
    | .axiomInfo _ =>
      unless Lean.wasOriginallyTheorem env c do bad := bad.push c
    | .opaqueInfo oi =>
      if oi.isUnsafe then bad := bad.push c; continue
      todo := todo ++ (← isawDataConstants (← instantiateMVars oi.value))
      -- a `partial def` keeps its body in the unsafe auxiliary: reject it, the body is not
      -- checkable
      if env.contains (c.str "_unsafe_rec") then bad := bad.push c
    | .inductInfo ii =>
      for k in ii.ctors do
        if let some ki := env.find? k then todo := todo ++ ki.type.getUsedConstants
    | .ctorInfo ki => todo := todo.push ki.induct
    | .recInfo ri => todo := todo ++ ri.all.toArray
    | _ =>
      if ci.isUnsafe then bad := bad.push c; continue
      if let some val := ci.value? (allowOpaque := true) then
        -- proofs inside data are not walked
        let val ← instantiateMVars val
        todo := todo ++ (← isawDataConstants val)
  return bad

open Lean Meta Elab Command in
/-- Transparency gate: reject a spec that reaches a model monadic function or uses choice in data.
-/
elab "#isaw_lint " id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let bad ← checkFormSpecTransparency n
  if bad.isEmpty then logInfo m!"isaw_lint {n}: ok"
  else throwError "isaw_lint {n}: rejected: {bad.toList}"

end IsaWitness.Std
