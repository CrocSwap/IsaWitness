/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeePhysical
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import IsaWitness.ModelIface.Step.Shims

/-! Derive source-level SEE exclusion using previously checked model actions. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Lean Meta Elab Command
open IsaWitness.Std.Kit.Tools.NoUser
namespace IsaWitness.Std.UserView.Decode
public section
set_option autoImplicit false
set_option Elab.async false

/-- Derive an exception-tag receipt for a model action using prior kernel-checked subactions. -/
elab "#system_nonsee " fn:ident : command => do
  let root ← resolveGlobalConstNoOverload fn
  let stem := `IsaWitness.Std.UserView.Decode.SystemNoSee
  let auxPrefix := stem ++ `_nu
  let result := stem ++ root
  liftTermElabM do
    let env ← getEnv
    let pred := mkConst ``nonSee
    let base : _root_.Std.HashMap Name Name := {}
    let base := base.insert ``ArmFull.Functions.PhysMemRead ``physicalRead_nonSee
    let base := base.insert ``ArmFull.Functions.PhysMemWrite ``physicalWrite_nonSee
    let base := base.insert ``ArmFull.Functions.FetchDescriptor ``fetchDescriptor_nonSee
    let cache ← IO.mkRef <| env.constants.fold (init := base) fun acc n _ =>
      if auxPrefix.isPrefixOf n then acc.insert (n.replacePrefix auxPrefix .anonymous) n
      else acc
    let decl ← getConstInfo root
    forallBoundedTelescope decl.type (some decl.type.getForallArity) fun xs _ => do
      let action := mkAppN (mkConst root) xs
      let expected ← judgeType pred action
      let proof ← proveCore cache stem pred action #[]
      let proof ← instantiateMVars proof
      let ty ← mkForallFVars xs expected
      let term ← mkLambdaFVars xs proof
      if term.hasMVar || term.hasFVar || term.hasSorry then
        throwError "Incomplete source proof for {root}"
      addDecl (.thmDecl {name := result, levelParams := [], type := ty, value := term})
      logInfo m!"{result}"
end
end IsaWitness.Std.UserView.Decode
