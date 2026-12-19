/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.AluWord
public import IsaWitness.Release.TwoRun.SimdSuccess
public import IsaWitness.Release.Export.FormsStepVectorLogicalReg

public section
namespace IsaWitness.Release.TwoRun
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms.TwoRun IsaWitness.Forms.TwoRun.Simd
open IsaWitness.Forms.Impl.Forms.VectorLogical.Eor
open IsaWitness.Release.Export.FormsStepVectorLogicalReg
set_option autoImplicit false
variable {I : State → Prop} {real : Type} [SailReal real]
variable {pub : List Loc} {pubMem : Nat → Prop} {R : State → Prop}

/-- AdvSIMD EOR with access granted. No source or destination vector has to be public. -/
theorem vectorWord_eor (x : Fields) (v : View) (hg : Granted v)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hocc : SInvOccIndep I)
    (hsee : ∀ s, I s → I { s with regs := Register.SEE.set form.seeIndex s.regs })
    (hz : ∀ z s, I s → I { s with regs := IsaWitness.Forms.Impl.SimdReg.updateZ (dst x) z s.regs })
    (hv : ∀ s, I s → view s.regs = v)
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hR : ∀ s, R s → UserReady form s ∧ s.regs.PSTATE.BTYPE = 0#2) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop [.z (dst x)]) Eq
      (__DecodeExecute (real := real) .__A64 (data.encode x))
      (__DecodeExecute (real := real) .__A64 (data.encode x)) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  refine decodeExecute_spair_of_srule_R data.encode x hpc (fun s _ hr => (hR s hr).1) hhalt ?_ ?_
  · intro pc s e t hi hr he
    let E := IsaWitness.Forms.Impl.VectorResult.sizedExecSpec sites dst value value_reads
    obtain ⟨u, hu⟩ := Simd.decodeOk (real := real) (d := data) rfl step_Eor E [4003] rfl x pc
      (hR s hr).1 (hR s hr).2
      (fun u hh => Simd.vectorOk hg (sites x) (dst x) (value x) u (hh.trans (hv s hi)))
    rw [hu] at he
    cases he
  · exact fun pc _ _ hu hu' hs =>
      seorVector_decode_pair step_Eor hf hocc hsee v hv real x hz
        (traps_of_granted hg _ _ _) pc hu hu' hs
end IsaWitness.Release.TwoRun
