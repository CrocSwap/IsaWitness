/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Interface.Ready
import IsaWitness.ModelIface.Step.Cycle.Internal.BranchWriteKeep
public section
/-! (card-kit lane L2, Doug D1999) `StepReady` survives the direct branches' bookkeeping writes:
the `SEE` index and `Branchtypetaken` (`B`, `B.cond`, `CBZ`), and with `BL` also `X30`. -/
set_option autoImplicit false
namespace IsaWitness.Export.BranchWriteKeep
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `SEE := see`, `Branchtypetaken := kind` (not `RESET`) keep `StepReady`. -/
theorem stepReady_dir (s : State) (see : Int) (kind : BranchType)
    (hk : kind ≠ .BranchType_RESET) (h : StepReady s) :
    StepReady { s with
      regs := (Register.Branchtypetaken.set kind (Register.SEE.set see s.regs)) } :=
  IsaWitness.Std.UserView.BranchWriteKeep.stepReady_dir s see kind hk h

/-- `SEE := see`, `X30 := v`, `Branchtypetaken := DIRCALL` keep `StepReady`. -/
theorem stepReady_link (s : State) (see : Int) (v : BitVec 64) (h : StepReady s) :
    StepReady { s with
      regs := (Register.Branchtypetaken.set .BranchType_DIRCALL
        (Register.R30.set v (Register.SEE.set see s.regs))) } :=
  IsaWitness.Std.UserView.BranchWriteKeep.stepReady_link s see v h

end IsaWitness.Export.BranchWriteKeep
