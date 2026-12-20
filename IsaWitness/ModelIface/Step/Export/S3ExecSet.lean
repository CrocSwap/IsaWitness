/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
import IsaWitness.ModelIface.Step.Cycle.Internal.S3ExecSet

public section
/-! [X] (D903): exports `ModelIface.Step.S3ExecSet.Facts` (closed instance). -/
set_option autoImplicit false

namespace IsaWitness.Export.S3ExecSet

instance facts
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts] :
    IsaWitness.ModelIface.Step.S3ExecSet.Facts where
  agree_of_disjoint := IsaWitness.ModelIface.Step.S3ExecSet.agree_of_disjoint_pf
  agreeAt_trans := IsaWitness.ModelIface.Step.S3ExecSet.agreeAt_trans_pf
  cycleExecReady_frames_value :=
    IsaWitness.ModelIface.Step.S3ExecSet.cycleExecReady_frames_value_pf

open ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

theorem cycleExecReady_of_agree
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    {s : State} {r : Regs}
    (hkeep : Agree (S3Narrow.branchReads ++ readyEqLocs) s.regs r)
    (hbtt : BttNotReset r) (phase : CycleExecReady s) :
    CycleExecReady { s with regs := r } :=
  IsaWitness.ModelIface.Step.S3ExecSet.cycleExecReady_of_agree_pf hkeep hbtt phase

end IsaWitness.Export.S3ExecSet
