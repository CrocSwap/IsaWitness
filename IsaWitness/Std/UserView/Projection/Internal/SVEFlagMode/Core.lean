/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.Exception.Never
public import IsaWitness.Std.UserView.Fetch.Internal.FetchFaultOutcome
public import IsaWitness.Std.Kit.Core.SuccessFrame
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all IsaWitness.Std.Model.Run

public section
namespace IsaWitness.Std.UserView.SVEFlagMode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core.SuccessFrame
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

/-- Controls unchanged by a successful ordinary A64 vector action. -/
def decoderCutMode (s : State) :=
  (s.regs.FeatureImpl, s.regs.PSTATE.nRW, s.regs.Branchtypetaken)

private noncomputable def pstateWrite (update : ProcState → ProcState) : SailM Unit := do
  let old ← readReg Register.PSTATE
  writeReg Register.PSTATE (update old)

private theorem pstateWrite_decoderCutMode (update : ProcState → ProcState)
    (width : ∀ old, (update old).nRW = old.nRW) :
    Preserves decoderCutMode (pstateWrite update) := by
  intro before value after actual
  cases value
  let projected : State := { before with regs := Register.PSTATE.set (update before.regs.PSTATE) before.regs }
  have expected : pstateWrite update before = .ok () projected := rfl
  have same := (EStateM.Result.ok.inj (expected.symm.trans actual)).2
  subst after
  simp only [decoderCutMode, projected, Register.PSTATE_set, width]

noncomputable def writeNZCV (flags : BitVec 4) : SailM Unit := do
  pstateWrite fun p => { p with N := Sail.BitVec.extractLsb flags 3 3 }
  pstateWrite fun p => { p with Z := Sail.BitVec.extractLsb flags 2 2 }
  pstateWrite fun p => { p with C := Sail.BitVec.extractLsb flags 1 1 }
  pstateWrite fun p => { p with V := Sail.BitVec.extractLsb flags 0 0 }

theorem writeNZCV_decoderCutMode (flags : BitVec 4) :
    Preserves decoderCutMode (writeNZCV flags) := by
  unfold writeNZCV
  refine bind_preserves decoderCutMode _ _ (pstateWrite_decoderCutMode _ (fun _ => rfl)) fun _ => ?_
  refine bind_preserves decoderCutMode _ _ (pstateWrite_decoderCutMode _ (fun _ => rfl)) fun _ => ?_
  refine bind_preserves decoderCutMode _ _ (pstateWrite_decoderCutMode _ (fun _ => rfl)) fun _ => ?_
  exact pstateWrite_decoderCutMode _ (fun _ => rfl)

theorem occLabel_decoderCutMode (site : Nat) :
    Preserves decoderCutMode (PreSail.occLabel site : SailM ChoiceLabel) := by
  intro before value after result
  rw [occLabel_run] at result
  cases result
  rfl

theorem abort_decoderCutMode (va : BitVec 64) (fault : FaultRecord) :
    Preserves decoderCutMode (AArch64_Abort va fault) :=
  never_preserves decoderCutMode _ (IsaWitness.Std.Exception.abortNeverReturns va fault)

theorem takeException_decoderCutMode (el : BitVec 2) (record : ExceptionRecord)
    (address : BitVec 64) (offset : Int) :
    Preserves decoderCutMode (AArch64_TakeException el record address offset) :=
  never_preserves decoderCutMode _ (IsaWitness.Std.Exception.Never.takeException el record address offset)

end IsaWitness.Std.UserView.SVEFlagMode
end
