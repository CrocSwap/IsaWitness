/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.Agree
public import IsaWitness.Std.Kit.FeatureGate

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std
namespace IsaWitness.Std.Forms.System.IsbBody

set_option autoImplicit false
set_option maxRecDepth 8192

def reads : List Loc := .field .FeatureImpl :: .bBool .__isb_is_branch :: BtiStep.btiReads

def branchRecord (s : State) : Call Unit :=
  .profile (.brbeBranch .BranchType_DIR false (BitVec.addInt s.regs._PC 4))

def speRecord (s : State) : Call Unit := .profile (.speOnIsb s.regs._PC)

def spe (k : Prog) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_SPE) (.call speRecord (fun _ => k)) k

def recordBranch : State → Bool := fun s =>
  featureAt s.regs .FEAT_BRBE && Register.__isb_is_branch.get s.regs

def prog : Prog :=
  .call (fun _ => .barrier (.Barrier_ISB ())) fun _ =>
    .test recordBranch (.call branchRecord (fun _ => spe .done)) (spe .done)

end IsaWitness.Std.Forms.System.IsbBody
