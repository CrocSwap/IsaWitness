/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.AluWord
public import IsaWitness.Release.Export.TwoRunMadd

public section
namespace IsaWitness.Release.TwoRun.AluWord
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl.Forms.Multiply
open IsaWitness.Release.Export.FormsStepLeadingCountMul
set_option autoImplicit false
variable {I : State → Prop} {real : Type} [SailReal real] [SailReal.Laws real]
variable {pub : List Loc} {pubMem : Nat → Prop} {R : State → Prop}

/-- Decode and execute either width of MADD, including MUL when Ra is the zero register. -/
theorem aluWord_madd (x : Madd.Fields)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Madd.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Madd.data.encode x)) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have ready (s : State) (h : I s) (hr : R s) : UserReady Madd.form s :=
    hI.ready (by decide) rfl h (hR s hr)
  refine decodeExecute_spair_of_srule_R Madd.data.encode x hpc ready hI.halt ?_ ?_
  · intro pc s e t h hr he
    have hp : NoFailProg ((execSpec Madd.op Madd.operands).prog x) :=
      NoFailProg.bumps (.setRegs .done) _
    obtain ⟨u, hu⟩ := btiStep_decode_ok (real := real) rfl step_madd_data x pc
      (ready s h hr) (btiFault_of_btype (hI.btype s h)) hp
    rw [hu] at he
    cases he
  · exact fun pc _ _ hu hu' hs =>
      smadd_decode_pair step_madd_data hf hI.occ (hI.see _) real x hI.wx pc hu hu' hs

end IsaWitness.Release.TwoRun.AluWord
