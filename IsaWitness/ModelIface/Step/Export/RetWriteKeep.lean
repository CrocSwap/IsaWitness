/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Interface.Ready
import IsaWitness.ModelIface.Step.Cycle.Internal.RetWriteKeep
import IsaWitness.ModelIface.Step.Agreement.Internal.CycleReads

public section

/-! [X] (boss 08:55Z, RET card arm) `StepReady` survives `ret`'s branch bookkeeping writes: the
`SEE` index, `BTypeNext := 0` and `Branchtypetaken := RET` (`Release.Export.SvebRet.retRegs` after
the `SEE` set). Proved by `Step.Cycle.Internal.RetWriteKeep` in the `stepReady_bookkeeping` style:
the readiness queries do not read these fields, and `RET ≠ RESET` keeps `BttNotReset`. -/
set_option autoImplicit false

namespace IsaWitness.Export.RetWriteKeep
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem stepReady_ret (s : State) (see : Int) (h : StepReady s) :
    StepReady { s with regs := (Register.Branchtypetaken.set .BranchType_RET
      (Register.BTypeNext.set 0#2 (Register.SEE.set see s.regs))) } :=
  IsaWitness.Std.UserView.RetWriteKeep.stepReady_ret s see h

/-- `ret`'s branch-type writes alone (`Release.Export.SvebRet.retRegs s.regs`). -/
theorem stepReady_retRegs (s : State) (h : StepReady s) :
    StepReady { s with regs := (Register.Branchtypetaken.set .BranchType_RET
      (Register.BTypeNext.set 0#2 s.regs)) } :=
  IsaWitness.Std.UserView.RetWriteKeep.stepReady_retRegs s h

/-- Re-export (sve-byte): readiness depends only on the registers. -/
theorem stepReady_same_regs {s t : State} (regs : t.regs = s.regs) (h : StepReady s) :
    StepReady t :=
  IsaWitness.Std.UserView.CycleReads.stepReady_same_regs regs h

end IsaWitness.Export.RetWriteKeep
