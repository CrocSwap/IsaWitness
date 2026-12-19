/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Entry
public import IsaWitness.ModelIface.Step.Interface.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
namespace IsaWitness.Release.Export.UserEntryExamples
open ArmFull IsaWitness.Std IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false

private theorem current : ExecInvW [] st st :=
  ⟨⟨entry, fun k _ => UserView.LocAlg.copy_self k _⟩, rfl⟩

theorem sameReadState :
    IsaWitness.ModelIface.Step.S3DcKit.Facts ∧
      ∃ (W : Footprint) (sX s t : State),
        t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ ExecInvW W sX s := by
  haveI := SveV1.stepSupplier
  exact ⟨inferInstance, [], st, st, st, rfl, rfl, rfl, current⟩

theorem changeSee :
    ∃ (s : State) (r : Regs) (see : Int),
      ExecInvW [] s s ∧ r = Register.SEE.set see s.regs :=
  ⟨st, Register.SEE.set 1 st.regs, 1, current, rfl⟩

theorem byteRows :
    ∃ rows : List (Option Nat × Nat × Bool), ∀ row ∈ rows, row.2.1 = 1 := by
  refine ⟨[(some 0, 1, false), (some 1, 1, false)], ?_⟩
  decide +kernel

end IsaWitness.Release.Export.UserEntryExamples
