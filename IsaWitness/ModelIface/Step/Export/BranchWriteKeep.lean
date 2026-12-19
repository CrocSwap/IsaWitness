/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Interface.Ready
import IsaWitness.ModelIface.Step.Cycle.Internal.BranchWriteKeep
public section
/-! (card-kit lane L2, Doug D1999) `StepReady` survives the direct and indirect branches' bookkeeping writes:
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

/-- The SEE, next branch type and indirect branch writes of BR keep the profiling
and user readiness conditions for every computed next branch type. -/
theorem stepReady_indir (s : State) (see : Int) (next : BitVec 2) (h : StepReady s) :
    StepReady { s with regs := (Register.Branchtypetaken.set .BranchType_INDIR
      (Register.BTypeNext.set next (Register.SEE.set see s.regs))) } := by
  let r := Register.Branchtypetaken.set .BranchType_INDIR
    (Register.BTypeNext.set next (Register.SEE.set see s.regs))
  have hw := IsaWitness.Std.UserView.BranchWriteKeep.stepReady_branchWrite s r h
    (by simp [BttNotReset, r])
  suffices eq : ({ s with regs := r } : State) =
      Kit.Closure.WKeep.W IsaWitness.Std.UserView.BranchWriteKeep.branchWriteReg r s by
    rw [← eq] at hw
    exact hw
  simp only [IsaWitness.Std.Kit.Closure.WKeep.W,
    IsaWitness.Std.UserView.BranchWriteKeep.branchWriteReg, r,
    Register.Branchtypetaken, Register.BTypeNext, Register.SEE, Regs.ref_Int]
  congr 2

end IsaWitness.Export.BranchWriteKeep
