/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.ModelIface.Step.Shims

/-!
# `ModelIface.Step.TwoRun.CycleReset`: the cycle's reset check is a no-op off reset (D1678, D1687)

`resetCheck` reads `Branchtypetaken`. When that is not `BranchType_RESET` (`BttNotReset`, a field
of `StepReady`) it returns `()` and leaves the state unchanged (`resetCheck_run`). This is a public
copy of the private `resetCheck_notReset` lemmas of the S3 cycle modules, for the C6 prologue
pairing and the sequential cycle lemma.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- Single run: off reset, `resetCheck` is `pure ()`. -/
theorem resetCheck_run (s : State) (h : BttNotReset s.regs) : resetCheck s = .ok () s := by
  unfold BttNotReset at h
  have hb : (s.regs.Branchtypetaken == BranchType.BranchType_RESET) = false := by
    cases hx : s.regs.Branchtypetaken <;> first | exact absurd hx h | rfl
  simp [resetCheck, bind, EStateM.bind, PreSail.readReg_apply, readReg, hb, pure, EStateM.pure]

end IsaWitness.ModelIface.Step.TwoRun
