module
public import IsaWitness.Std.Cycle.Proof.S3StraddleOkR

/-! # Splitting a walk-parameter program at its VA-range block (plan item 3.6)

`#extract_vr_block blk suf prog from f` walks the bind chain of `f` to the block that branches on the VA range
(`varange == VARange_LOWER`), defines it as `blk` (abstracted over `f`'s parameters and the values bound before it),
names the continuation after it `suf`, and defines `prog`: `f` with both replaced by the calls. `prog` is `f` by definitional unfolding, so a
proof about `f` can be stated about `prog`, and the block's facts proved apart from the rest of the program. -/

open Lean Meta Elab Command

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Cycle.Proof.S3StraddleVrBlock

/-- Find the VA-range block under the bind chain `e` (binders `fvs` so far). Returns the block, abstracted over
`fvs`, and `e` with the block replaced by `blkC` applied to `fvs`. -/
meta partial def splitVrBlock (blkC sufC : Expr) (e : Expr) (fvs : Array Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let e ← whnfCore e.consumeMData
  unless e.isAppOfArity ``Bind.bind 6 do return none
  let args := e.getAppArgs
  let x ← whnfCore (args[4]!).consumeMData
  if x.isAppOf ``ite && ((x.getAppArgs[1]!).find? (·.isConstOf ``VARange.VARange_LOWER)).isSome then
    return some (← mkLambdaFVars fvs x, ← mkLambdaFVars fvs args[5]!,
      mkAppN e.getAppFn ((args.set! 4 (mkAppN blkC fvs)).set! 5 (mkAppN sufC fvs)))
  match (args[5]!).consumeMData with
  | .lam n ty b bi =>
    withLocalDecl n bi ty fun fv => do
      let some (blk, suf, body') ← splitVrBlock blkC sufC (b.instantiate1 fv) (fvs.push fv) | return none
      return some (blk, suf, mkAppN e.getAppFn (args.set! 5 (← mkLambdaFVars #[fv] body')))
  | _ => return none

elab "#extract_vr_block " bn:ident ppSpace sn:ident ppSpace pn:ident " from " d:ident : command => liftTermElabM do
  let ci ← getConstInfo d.getId
  let some v := ci.value? | throwError "no value"
  let r ← lambdaTelescope v fun ps body => do
    let some (blk, suf, body') ← splitVrBlock (mkAppN (mkConst bn.getId) ps) (mkAppN (mkConst sn.getId) ps) body #[]
      | return none
    return some (← mkLambdaFVars ps blk, ← mkLambdaFVars ps suf, ← mkLambdaFVars ps body')
  let some (blk, suf, prog) := r | throwError "no VA-range block found"
  addDecl (.defnDecl (mkDefinitionValEx bn.getId [] (← inferType blk) blk (.regular 0) .safe []))
  addDecl (.defnDecl (mkDefinitionValEx sn.getId [] (← inferType suf) suf (.regular 0) .safe []))
  addDecl (.defnDecl (mkDefinitionValEx pn.getId [] ci.type prog (.regular 0) .safe []))

end IsaWitness.Std.Cycle.Proof.S3StraddleVrBlock
