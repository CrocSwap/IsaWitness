/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InterruptSurvey
import IsaWitness.ModelIface.Arch.Export.QuietPoll

/-!
# A pending interrupt is not overlooked

The counterpart of `QuietPoll`: at EL0, with a physical interrupt pending in the GIC, PSTATE.I open
and no virtual interrupt routed to EL0, `TakePendingInterrupts` cannot answer "nothing taken". An
error of the model is not excluded, and which level takes the interrupt is not stated. Conditions:
FEAT_NMI and FEAT_TME absent, and HCR_EL2.TGE = 1.
-/

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
namespace IsaWitness.Release.Export.InterruptTaken
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.ModelIface.Arch.Export
set_option autoImplicit false

/-- With an IRQ pending and PSTATE.I open, the poll at EL0 cannot answer "nothing taken". -/
theorem poll_takes (s : IsaWitness.Std.State) (req : InterruptReq) (user : Debug.UserCtx s)
    (noNmi : featureAt s.regs .FEAT_NMI = false) (noTme : featureAt s.regs .FEAT_TME = false)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1)
    (op : s.regs.PSTATE.I = 0#1)
    (pend : (Register.__GIC_Pending.get s.regs).isSome = true) (want : req.take_IRQ = true)
    (t : IsaWitness.Std.State) : TakePendingInterrupts req s ≠ .ok false t := by
  refine InterruptSurvey.poll_takes_of_virtual s req user noTme op pend want
    (fun t mask same => ?_) t
  obtain ⟨u, run, fr⟩ := QuietPoll.virtual_quiet t mask (same.1 ▸ user.el0) (same.1 ▸ noNmi)
    (by rw [same.1]; exact .inl tge)
  exact ⟨u, run, fr.1, fr.2.1, fr.2.2.1, fr.2.2.2⟩

end IsaWitness.Release.Export.InterruptTaken
