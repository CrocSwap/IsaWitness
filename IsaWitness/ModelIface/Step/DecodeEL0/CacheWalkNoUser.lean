/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkPhysicalNoUser
import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkPhysicalNoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Lean Meta Elab Command
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Tools.NoUser
namespace IsaWitness.Std.UserView.Decode.CacheWalk
public section
set_option autoImplicit false
set_option Elab.async false

/-- Derive an exception-tag receipt for a model action using prior kernel-checked subactions. -/
elab "#cache_walk_no_user " fn:ident : command => do
  let root ← resolveGlobalConstNoOverload fn
  let stem := `IsaWitness.Std.UserView.Decode.CacheWalk.NoUserActions
  let auxPrefix := stem ++ `_nu
  let result := stem ++ root
  liftTermElabM do
    let env ← getEnv
    let pred := mkConst ``noUserTag
    let base : _root_.Std.HashMap Name Name := {}
    let base := base.insert ``ArmFull.Functions.PhysMemRead ``physicalRead_noUser
    let base := base.insert ``ArmFull.Functions.PhysMemWrite ``physicalWrite_noUser
    let base := base.insert ``ArmFull.Functions.FetchDescriptor ``fetchDescriptor_noUser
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
      if term.hasMVar || term.hasFVar || term.hasSorry then throwError
          "Incomplete source proof for {root}"
      addDecl (.thmDecl {name := result, levelParams := [], type := ty, value := term})
      logInfo m!"{result}"
end
end IsaWitness.Std.UserView.Decode.CacheWalk

public section
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000
set_option Elab.async false
#cache_walk_no_user ArmFull.Functions.AArch64_MemSwapTableDesc
#cache_walk_no_user ArmFull.Functions.AArch64_S2InitialTTWState
#cache_walk_no_user ArmFull.Functions.AArch64_S2Walk
#cache_walk_no_user ArmFull.Functions.AArch64_S2Translate
#cache_walk_no_user ArmFull.Functions.AArch64_S1Walk
#cache_walk_no_user ArmFull.Functions.AArch64_S1Translate
#cache_walk_no_user ArmFull.Functions.AArch64_FullTranslate
namespace IsaWitness.Std.UserView.Decode.CacheWalk

/-- The full walk can return raw model errors, including an inaccessible translation descriptor.
All successful and failing paths exclude user exceptions. -/
theorem fullTranslate_noUser (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) :
    NoUser (AArch64_FullTranslate va acc aligned) :=
  NoUserActions.ArmFull.Functions.AArch64_FullTranslate va acc aligned

end IsaWitness.Std.UserView.Decode.CacheWalk
end
