/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSpAlignProjection
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Run
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.UserFaultExamples
open ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.ModelIface
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config storeAcc)
open IsaWitness.Cycle.Proof.User.Faults (ExecInvP)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
attribute [local instance] SveV1.stepSupplier

private theorem initial : ExecInvP [] st st :=
  ⟨⟨⟨entry, fun k _ => LocAlg.copy_self k _⟩, rfl⟩, fun k _ => LocAlg.copy_self k _⟩

theorem readyAbort :
    ModelFacts.ForArch ∧ Step.StepFacts ∧ Arch.UserEntryVlow.Facts ∧
      Arch.UserEntryFlags.Facts ∧ Step.S3DataAbort.Facts ∧
      ∃ u : State, CycleExecReady u ∧ ExecFrame u.regs ∧ ∃ acc : AccessDescriptor,
        (acc.acctype == .AccessType_IFETCH) = false ∧ ∃ z : State, z.regs = u.regs :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    st, entry.1, entry.2.1, storeAcc, rfl, st, rfl⟩

theorem unalignedAccess :
    ModelFacts.ForArch ∧ Step.StepFacts ∧ Arch.UserEntryVlow.Facts ∧
      Arch.UserEntryFlags.Facts ∧ Step.S3DataAbort.Facts ∧
      ∃ (W : Footprint) (sX s : State) (_ _ : State → Prop), ExecInvP W sX s ∧
        ∃ (_ : BitVec 64) (acc : AccessDescriptor),
          acc.ls64 = false ∧ (acc.acctype == .AccessType_IFETCH) = false :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    [], st, st, ExecInvP [] st, ExecW st, initial, 1#64, storeAcc, rfl, rfl⟩

theorem stackEntry :
    Step.StepFacts ∧ Arch.S3TakeExcSveSme.Facts ∧ Arch.UserEntryVlow.Facts ∧
      Arch.UserEntryFlags.Facts ∧
      ∃ (W : Footprint) (sX s : State) (_ _ : State → Prop), ExecInvP W sX s :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    [], st, st, ExecInvP [] st, ExecW st, initial⟩

end IsaWitness.Release.Export.UserFaultExamples
