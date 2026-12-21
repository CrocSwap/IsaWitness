/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.S3TimedWait.CoreDefs
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Step.Interface.S3TimedWait
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3TimedWait.Wfi

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3TimedWait.Wfi
set_option autoImplicit false

theorem timedWait_trace :
    ∀ [IsaWitness.ModelIface.Step.StepFacts],
      IsaWitness.ModelIface.Step.S3DcVa.EdscrPreserved12 →
        ∀ {W : IsaWitness.Std.Footprint},
          List.Pairwise.{0} IsaWitness.Std.Exception.Disj W →
            (∀ (l : IsaWitness.Std.Loc),
                Membership.mem.{0, 0} IsaWitness.ModelIface.Step.S3TimedWait.waitStateLocsTW l →
                  Membership.mem.{0, 0} W l) →
              ∀ {sX u : IsaWitness.Std.State} {Iw E : IsaWitness.Std.State → Prop},
                IsaWitness.Std.Cycle.Proof.ExecInvW W sX u →
                  (∀ (t : IsaWitness.Std.State),
                      IsaWitness.Std.Cycle.Proof.ExecInvW W sX t → E t) →
                    IsaWitness.ModelIface.Step.S3TimedWait.WfxEl12Trace W sX E →
                      IsaWitness.ModelIface.Step.S3TimedWait.WfxEl3Callback W sX Iw E →
                        ∀ (tw : IsaWitness.Std.TimedWait),
                          IsaWitness.ModelIface.Step.S3DcVa.StepOK
                            (IsaWitness.Std.Cycle.Proof.ExecInvW W sX) Iw E
                            ((IsaWitness.Std.Call.userSys
                                  (IsaWitness.Std.UserSysOp.timedWait tw)).run
                              u) :=
  @_root_.IsaWitness.ModelIface.Step.S3TimedWait.timedWait_trace

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3TimedWait.Wfi
