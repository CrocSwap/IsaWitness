/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeeCache
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeePhysical
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Lean Meta Elab Command
open Sail ArmFull IsaWitness.Std.Kit.Tools.NoUser
namespace IsaWitness.Std.UserView.Decode
@[expose] public section
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- A raw architectural throw can inhabit an early-return result type directly. -/
def earlyOuterThrow (ρ β : Type) (e : exception) (_h : nonSee e) : SailME ρ β :=
  (ArmFull.sailThrow e : SailM (Except (EE ρ) β))

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem earlyOuterThrow_nonSee (ρ β : Type) (e : exception) (h : nonSee e) :
    NoUserEBut nonSee (earlyOuterThrow ρ β e h) := by
  constructor
  · intro s u t eq
    change EStateM.Result.error (Sail.Error.User e) s = EStateM.Result.error (.User u) t at eq
    cases eq
    exact h
  · intro s u t eq
    cases eq

/-- Give raw throws at an early-return type an explicit checked exception-channel rule. -/
meta def explicitEarlyThrows (body : Expr) : MetaM Expr :=
  Meta.transform body (pre := fun a => do
    unless a.isAppOfArity ``ArmFull.sailThrow 2 do return .continue
    let xs := a.getAppArgs
    let result ← whnfR xs[0]!
    unless result.isAppOfArity ``Except 2 do return .continue
    let error ← whnfR result.getAppArgs[0]!
    unless error.isAppOfArity ``Sum 2 do return .continue
    let e := xs[1]!
    let ok ← mkEqRefl (mkConst ``Bool.false)
    unless ← isDefEq (← inferType ok) (mkApp (mkConst ``nonSee) e) do return .continue
    let replacement := mkAppN (mkConst ``earlyOuterThrow)
        #[error.getAppArgs[1]!, result.getAppArgs[1]!, e, ok]
    unless ← isDefEq a replacement do throwError "Unexpected outer throw type"
    return .done replacement)

/-- Check the source body with explicit early-return throws and register its reusable receipt. -/
elab "#system_nonsee_early " fn:ident : command => do
  let root ← resolveGlobalConstNoOverload fn
  let stem := `IsaWitness.Std.UserView.Decode.SystemNoSee
  let auxPrefix := stem ++ `_nu
  liftTermElabM do
    let env ← getEnv
    let base : _root_.Std.HashMap Name Name := {}
    let base := base.insert ``ArmFull.Functions.PhysMemRead ``physicalRead_nonSee
    let base := base.insert ``ArmFull.Functions.PhysMemWrite ``physicalWrite_nonSee
    let base := base.insert ``ArmFull.Functions.FetchDescriptor ``fetchDescriptor_nonSee
    let cache ← IO.mkRef <| env.constants.fold (init := base) fun acc n _ =>
      if auxPrefix.isPrefixOf n then acc.insert (n.replacePrefix auxPrefix .anonymous) n
      else acc
    let .defnInfo decl ← getConstInfo root | throwError "Expected a model definition"
    forallBoundedTelescope decl.type (some decl.type.getForallArity) fun xs _ => do
      let action := mkAppN (mkConst root) xs
      let body ← explicitEarlyThrows (mkAppN decl.value xs).headBeta
      let expected ← judgeType (mkConst ``nonSee) action
      let cuts := #[(mkConst ``earlyOuterThrow, mkConst ``earlyOuterThrow_nonSee)]
      let proof ← proveCore cache stem (mkConst ``nonSee) body cuts
      let ty ← mkForallFVars xs expected
      let term ← mkLambdaFVars xs (← instantiateMVars proof)
      if term.hasMVar || term.hasFVar || term.hasSorry then
        throwError "Incomplete source proof for {root}"
      addDecl (.thmDecl {name := auxPrefix ++ root, levelParams := [], type := ty, value := term})

#system_nonsee_early ArmFull.Functions.AArch64_UnallocatedSysRegAccess
end
end IsaWitness.Std.UserView.Decode
