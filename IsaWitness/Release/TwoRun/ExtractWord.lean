/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.AluWord
public import IsaWitness.Release.Export.TwoRunExtract

public section
namespace IsaWitness.Release.TwoRun.AluWord
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl.Forms.Extract
open IsaWitness.Release.Export.FormsStepDataProcImm
set_option autoImplicit false
variable {I : State → Prop} {real : Type} [SailReal real] [SailReal.Laws real]
variable {pub : List Loc} {pubMem : Nat → Prop} {R : State → Prop}

/-- Decode and execute a valid EXTR. Operand values can differ even for
the equal-source rotate alias. Only the destination footprint is dropped. -/
theorem aluWord_extr (x : Extr.Fields) (hx : bad (Extr.operands x) = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Extr.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Extr.data.encode x)) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have ready (s : State) (h : I s) (hr : R s) : UserReady Extr.form s :=
    hI.ready (by decide) rfl h (hR s hr)
  refine decodeExecute_spair_of_srule_R Extr.data.encode x hpc ready hI.halt ?_ ?_
  · intro pc s e t h hr he
    have hp : NoFailProg ((execSpec Extr.operands).prog x) := by
      change NoFailProg (execProg (Extr.operands x))
      simp only [execProg, hx, Bool.false_eq_true, ↓reduceIte]
      exact .setRegs .done
    obtain ⟨u, hu⟩ := btiStep_decode_ok (real := real) rfl step_extr_data x pc
      (ready s h hr) (btiFault_of_btype (hI.btype s h)) hp
    rw [hu] at he
    cases he
  · exact fun pc _ _ hu hu' hs =>
      sextr_decode_pair step_extr_data hf hI.occ (hI.see _) real x hI.wx pc hu hu' hs

end IsaWitness.Release.TwoRun.AluWord
