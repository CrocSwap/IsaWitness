/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.CycleEnd.Slice2
/-!
# `CycleEnd.Slice3`: `CycAg` for `AArch32_IncrementCycleCounter`

Kernel-checked by `#scoped_call_slice` with `cyc_step`. `Halt` and the guarded callers are skipped:
they are proved under `PmeOff` by hand.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.UserView.RegisterAgreement

namespace IsaWitness.Std.Debug.CycleEnd
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
@[expose] public section

/-- By hand: the overflow test's width depends on `PMCR.LC`, so `RL.iteG` takes the test whole and
the overflow branch composes the four proved accessors. -/
theorem Auto.ArmFull.Functions.AArch32_IncrementCycleCounter (u : Unit) :
    CycAg (AArch32_IncrementCycleCounter u) := by
  cases u
  unfold _root_.ArmFull.Functions.AArch32_IncrementCycleCounter
  refine cycClosed.bind _ _ ?_ (fun w6 => ?_)
  · cyc_step
  · cases w6
    · rw [ite_eq_right Bool.false_ne_true]
      exact cycClosed.pure ()
    · rw [ite_eq_left rfl]
      refine cycClosed.bind _ _ ?_ (fun w7 => ?_)
      · cyc_step
      · refine cycClosed.bind _ _ ?_ (fun _ => ?_)
        · cyc_step
        · refine cycClosed.bind _ _ ?_ (fun w8 => ?_)
          · cyc_step
          · dsimp only
            refine IsaWitness.Std.Kit.Closure.RL.iteG cycClosed _ _ _ ?_ (cycClosed.pure ())
            exact cycClosed.bind _ _ (Auto.ArmFull.Functions.PMOVSSET_read ()) fun w9 =>
              cycClosed.bind _ _ (Auto.ArmFull.Functions.PMOVSSET_write _) fun _ =>
                cycClosed.bind _ _ (Auto.ArmFull.Functions.PMOVSR_read ()) fun w10 =>
                  Auto.ArmFull.Functions.PMOVSR_write _

end
end IsaWitness.Std.Debug.CycleEnd
