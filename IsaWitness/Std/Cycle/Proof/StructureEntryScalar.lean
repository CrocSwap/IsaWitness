/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureEntryWord
import all IsaWitness.Std.Cycle.Proof.LaneRunDefs

/-! # D393 StructureEntryScalar: a structure-load entry keeps every scalar user register

At a structure-load entry only low vector lanes may change: the PC, SP, the general registers, the flags, FPCR,
FPSR and both thread registers equal those at the start (`StructureEntry.scalar`, `StructureEntry.scalarRegs`). -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Exception.SvcDecode
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {real : Type} [SailReal real]

/-- **StructureEntryScalar**, record form: the end projection is the start projection with new vector lanes. -/
theorem StructureEntry.scalar (H : S3Hyp inv s c acc) (h : StructureEntry real inv s t) :
    {projRegs s with vlow := (projRegs t).vlow} = projRegs t := by
  obtain ⟨_, _, ⟨_, _, _, _, agree⟩, _⟩ := h.wordBound H
  exact agree.1

/-- **StructureEntryScalar**, field form. -/
theorem StructureEntry.scalarRegs (H : S3Hyp inv s c acc) (h : StructureEntry real inv s t) :
    (projRegs t).pc = (projRegs s).pc ∧ (projRegs t).sp = (projRegs s).sp ∧
      (projRegs t).gpr = (projRegs s).gpr ∧ (projRegs t).n = (projRegs s).n ∧
      (projRegs t).z = (projRegs s).z ∧ (projRegs t).c = (projRegs s).c ∧ (projRegs t).v = (projRegs s).v ∧
      (projRegs t).fpControl = (projRegs s).fpControl ∧ (projRegs t).fpStatus = (projRegs s).fpStatus ∧
      (projRegs t).tlsRW = (projRegs s).tlsRW ∧ (projRegs t).tlsRO = (projRegs s).tlsRO := by
  have e := h.scalar H
  exact ⟨(congrArg UserRegs.pc e).symm, (congrArg UserRegs.sp e).symm, (congrArg UserRegs.gpr e).symm,
    (congrArg UserRegs.n e).symm, (congrArg UserRegs.z e).symm, (congrArg UserRegs.c e).symm,
    (congrArg UserRegs.v e).symm, (congrArg UserRegs.fpControl e).symm, (congrArg UserRegs.fpStatus e).symm,
    (congrArg UserRegs.tlsRW e).symm, (congrArg UserRegs.tlsRO e).symm⟩

end
end IsaWitness.Std.Cycle.Proof
