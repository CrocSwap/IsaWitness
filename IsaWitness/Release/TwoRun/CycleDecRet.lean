/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecAluShift
public import IsaWitness.Release.TwoRun.CycleDecAddSubImm
public import IsaWitness.Release.Export.FormsStepBranchGcs

/-! Transferring the register invariant between labels at a return instruction. -/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormsStep.BranchGcs
set_option autoImplicit false

/-- Labels that differ only in their register invariant are related when the state invariant
implies the target's register invariant. -/
theorem SLab.le_invSwap {pub : List Loc} {pubMem : Nat → Prop} {I I' : Regs → Prop}
    {sinv : State → Prop} (h : ∀ s, sinv s → I' s.regs) :
    SLab.Le ⟨⟨pub, pubMem, I⟩, sinv⟩ ⟨⟨pub, pubMem, I'⟩, sinv⟩ :=
  fun s s' hs => ⟨⟨hs.1.regs, hs.1.choice, hs.1.occ, hs.1.mem, h s hs.2.1, h s' hs.2.2⟩,
    hs.2.1, hs.2.2⟩

/-- From RET's label to the ALU label (`ProfInv` implies `NoBti`). -/
theorem prof_le_aluLab {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (h : ∀ s, sinv s → ProfInv s.regs) :
    SLab.Le ⟨⟨pub, pubMem, ProfInv⟩, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ :=
  SLab.le_invSwap fun s hs => profInv_noBti (h s hs)

/-- From the ALU label to RET's label, when the state invariant gives `ProfInv`. -/
theorem aluLab_le_prof {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (h : ∀ s, sinv s → ProfInv s.regs) :
    SLab.Le ⟨aluLab pub pubMem, sinv⟩ ⟨⟨pub, pubMem, ProfInv⟩, sinv⟩ :=
  SLab.le_invSwap h

/-- From the `GcsInv` label to the ALU label (`GcsInv` implies `NoBti`). -/
theorem gcs_le_aluLab {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (h : ∀ s, sinv s → GcsInv s.regs) :
    SLab.Le ⟨⟨pub, pubMem, GcsInv⟩, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ :=
  SLab.le_invSwap fun s hs => brInv_noBti (h s hs).1

/-- From the ALU label to the `GcsInv` label, when the state invariant gives `GcsInv`. -/
theorem aluLab_le_gcs {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (h : ∀ s, sinv s → GcsInv s.regs) :
    SLab.Le ⟨aluLab pub pubMem, sinv⟩ ⟨⟨pub, pubMem, GcsInv⟩, sinv⟩ :=
  SLab.le_invSwap h

end IsaWitness.Release.TwoRun
