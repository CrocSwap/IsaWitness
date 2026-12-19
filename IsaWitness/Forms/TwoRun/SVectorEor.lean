/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SimdAccessPair
public import IsaWitness.Forms.TwoRun.SimdWrite
public import IsaWitness.Forms.TwoRun.SimdTraps

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Loc State UserReady)
open IsaWitness.ModelIface LdstKit Regime BtiStep
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
open IsaWitness.Forms.Impl.Forms.VectorLogical.Eor
set_option autoImplicit false
variable [A : Facts] {er : Event → Event}

/-- EOR on 8B and 16B vectors. The access and writeback controls agree.
The source vectors, the old destination and the written value may differ.
The entire Z destination is removed from the public label. -/
theorem seorVector_decode_pair (hstep : data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {I : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep I)
    (hsee : ∀ s, I s → I { s with regs := Register.SEE.set form.seeIndex s.regs })
    (v : Simd.View) (hv : ∀ s, I s → Simd.view s.regs = v)
    (real : Type) [SailReal real] (x : Fields)
    (hz : ∀ z s, I s → I { s with regs := SimdReg.updateZ (dst x) z s.regs })
    (ht : Simd.Traps er ⟨aluLab pub pubMem,I⟩
      ((⟨aluLab pub pubMem,I⟩ : SLab).drop [.z (dst x)]) v)
    (pc : Int) {s t : State} (hu : UserReady form s) (hu' : UserReady form t)
    (hs : SLow ⟨aluLab pub pubMem,I⟩ s t) :
    SPairAt er ⟨aluLab pub pubMem,I⟩
      ((⟨aluLab pub pubMem,I⟩ : SLab).drop [.z (dst x)]) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (data.encode x)) s t := by
  let E := VectorResult.sizedExecSpec sites dst value value_reads
  refine sdecode_pair data rfl hstep (fun s h => BtiStep.covers form E form.seeIndex [4003] s h)
    (fun c hm s t h => btiCases_ctx E form.seeIndex [4003] hf c hm s t h.1)
    real x ?_ pc hu hu' hs
  intro c hm
  refine spair_btiCases (er := er) (S := ⟨aluLab pub pubMem,I⟩)
    (Se := ⟨aluLab pub pubMem,I⟩)
    (S' := (⟨aluLab pub pubMem,I⟩ : SLab).drop [.z (dst x)]) E form.seeIndex [4003] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
    hsee (fun _ h => h) x ?_ c hm real
  exact Simd.accessPath (Simd.pairPath hocc hv) ht.1 ht.2.1
    (fun _ _ => spair_raise_const (SLab.Le.refl _)) ht.2.2.1 ht.2.2.2
    (spair_bumps hocc (sites x) (Simd.writePair hocc hz hv (value x)))

end IsaWitness.Forms.TwoRun
