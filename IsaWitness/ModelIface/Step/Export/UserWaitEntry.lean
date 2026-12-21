/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.UserWaitEntry
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.WfxTrapEntry
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.WaitWfe
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.WaitWfi

public section
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3TimedWait
open IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT

namespace IsaWitness.ModelIface.Step.Export.UserWaitEntry
set_option autoImplicit false

theorem waitSteps [IsaWitness.ModelIface.Step.StepFacts]
    (hEd : EdscrPreserved12) {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    {sX u : State} {Iw E : State → Prop} (hI : ExecInvW W sX u)
    (hE : ∀ t, ExecInvW W sX t → E t)
    (done : WaitEntryDone W sX E) (el3 : WfxEl3Callback W sX Iw E) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.hint .SystemHintOp_WFE)).run u) ∧
    StepOK (ExecW sX) Iw E ((Call.userSys (.hint .SystemHintOp_WFI)).run u) :=
  ⟨hintWfePlainE3_stepOK_entry hWd hI hEd hE done el3 (Sail.Int.shiftl 1 64),
   hintWfiPlainE3_stepOK_entry hWd hI hEd hE done el3 (Sail.Int.shiftl 1 64)⟩

end IsaWitness.ModelIface.Step.Export.UserWaitEntry
