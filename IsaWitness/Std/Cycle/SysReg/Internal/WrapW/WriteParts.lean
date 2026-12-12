/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import Lean

/-!
# DISPRES W3: `AArch64_SysRegWrite` split at its 35 join points

Each source join point (`__do_jp`, one per wrapper phase) becomes its own definition `WriteParts.part<k>` over the
locals it uses, so every phase is proved in its own module under the 60 s budget. Inner join points are named first:
`part0` is the last phase. `sysRegWrite_parts_eq` restates the wrapper through the parts (`rfl`).
-/

public section
open Lean Meta Elab Command Term
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Cycle.Proof.SysGen.WrapW
set_option autoImplicit false

private meta partial def factorW (e : Expr) (locals : Array Expr) (count : IO.Ref Nat) : MetaM Expr := do
  let recurse := fun x => factorW x locals count
  match e with
  | .lam n ty body bi =>
    withLocalDecl n bi ty fun x => do
      let result ← factorW (body.instantiate1 x) (locals.push x) count
      mkLambdaFVars #[x] result
  | .letE n ty value body _ =>
    let value ← recurse value
    if ty.isForall && n.toString.contains "__do_jp" then
      let idx ← count.get
      count.set (idx + 1)
      let name := `IsaWitness.Std.Cycle.Proof.SysGen.WrapW.WriteParts ++ Name.mkSimple s!"part{idx}"
      let fv := (collectFVars {} value).fvarSet
      let used := locals.filter fun x => fv.contains x.fvarId!
      let val ← mkLambdaFVars used value
      let typ ← inferType val
      addDecl (.defnDecl { name, levelParams := [], type := typ, value := val, hints := .regular 1, safety := .safe })
      withLocalDeclD n ty fun x => do
        let rest ← factorW (body.instantiate1 x) (locals.push x) count
        return .letE n ty (mkAppN (mkConst name) used) (rest.abstract #[x]) false
    else
      withLocalDeclD n ty fun x => do
        let rest ← factorW (body.instantiate1 x) (locals.push x) count
        return .letE n ty value (rest.abstract #[x]) false
  | .app f x => return mkApp (← recurse f) (← recurse x)
  | .mdata md x => return .mdata md (← recurse x)
  | .proj n i x => return .proj n i (← recurse x)
  | _ => return e

run_cmd liftTermElabM do
  let source ← getConstInfoDefn ``AArch64_SysRegWrite
  let seq ← IO.mkRef 0
  let result ← factorW source.value #[] seq
  let root := `IsaWitness.Std.Cycle.Proof.SysGen.WrapW.WriteParts.wrapper
  addDecl (.defnDecl { name := root, levelParams := [], type := source.type, value := result, hints := .regular 1, safety := .safe })
  logInfo m!"MSR wrapper has {← seq.get} source join points"

private theorem sysRegWrite_parts_eq (op0 op1 crn crm op2 t : Int) :
    AArch64_SysRegWrite op0 op1 crn crm op2 t = WriteParts.wrapper op0 op1 crn crm op2 t := rfl

end IsaWitness.Std.Cycle.Proof.SysGen.WrapW
end
