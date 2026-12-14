/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorKit

/-! # Release.FormsStep.VectorLogicalImm: `FormData.Step` for 7 VectorLogical forms (D1080) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorLogicalImm
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit

private theorem immProg_eq (op q : BitVec 1) (cmode : BitVec 4) (imm8 : BitVec 8)
    (dst : Fin 32) :
    (if (IsaWitness.Forms.Impl.Forms.VectorLogical.Imm.selectOp cmode op q).isSome
     then IsaWitness.Forms.Impl.VectorResult.prog
       IsaWitness.Forms.Impl.Forms.VectorLogical.Imm.execSites dst
       (IsaWitness.Forms.Impl.Forms.VectorLogical.Imm.arithmetic
         ((IsaWitness.Forms.Impl.Forms.VectorLogical.Imm.selectOp cmode op q).getD
           .ImmediateOp_MOVI)
         (q == 1#1)
         (IsaWitness.Forms.Impl.Forms.VectorLogical.expanded op cmode imm8) dst)
     else Prog.raise (fun _ => .Error_Undefined ())) =
    VectorLogicalImm.immProg op q cmode imm8 dst := by
  unfold VectorLogicalImm.immProg
  by_cases h : (VectorLogicalImm.selectOp cmode op q).isSome = true
  · have h' : (IsaWitness.Forms.Impl.Forms.VectorLogical.Imm.selectOp cmode op q).isSome = true := h
    simp only [h, h', ↓reduceIte]
    exact vectorResult_prog_eq _ _ (fun _ => rfl)
  · have h' : (IsaWitness.Forms.Impl.Forms.VectorLogical.Imm.selectOp cmode op q).isSome ≠ true := h
    simp only [h, h']; rfl

private theorem guard_false_of_ne (w mask val : BitVec 32)
    (g : IsaWitness.ModelIface.Decode.SimdRouting.Guard)
    (h : g.test w = true → w &&& mask = val)
    (hne : w &&& mask ≠ val) : g.test w = false := by
  cases hg : g.test w
  · rfl
  · exact absurd (h hg) hne

private theorem bicImmGuard_implies (w : BitVec 32)
    (h : VectorLogicalImm.bicImmGuard.test
      w = true) :
    w &&& 3220708352#32 = 788534272#32 := by
  simp only [VectorLogicalImm.bicImmGuard,
    IsaWitness.ModelIface.Decode.SimdRouting.Guard.test,
    Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h1, h2, h3⟩
  have ext : ∀ (lo len : Nat) (k : BitVec len), BitVec.extractLsb' lo len w = k →
      ∀ j, (hj : j < len) → (hlo : lo + j < 32) → (w)[lo + j]'hlo = k[j]'hj :=
    fun lo len k hk j hj hlo => by
      have := congrArg (fun v => v.getLsbD j) hk
      have hjb : (j <b len) = true := decide_eq_true hj
      rw [BitVec.getLsbD_extractLsb', hjb, Bool.true_and, BitVec.getLsbD_eq_getElem,
        BitVec.getLsbD_eq_getElem] at this
      exact this
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 10 3 5#3 h3 0 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 10 3 5#3 h3 1 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 10 3 5#3 h3 2 (by omega) (by omega)
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 1504#11 h2 0 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 1504#11 h2 1 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 1504#11 h2 2 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 1504#11 h2 3 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 1504#11 h2 4 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 1504#11 h2 5 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 1504#11 h2 6 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 1504#11 h2 7 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 1504#11 h2 8 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 1504#11 h2 9 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 1504#11 h2 10 (by omega) (by omega)
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 31 1 0#1 h1 0 (by omega) (by omega)
  omega

private theorem fmovEarlierGuard_implies (x : Forms.VectorLogical.FmovImmediate.Fields)
    (h : VectorLogicalFmovUshl.fmovEarlierGuard.test
      (Forms.VectorLogical.FmovImmediate.encode x) = true) :
    (Forms.VectorLogical.FmovImmediate.encode x) &&& 3220765696#32 = 251720704#32 := by
  simp only [VectorLogicalFmovUshl.fmovEarlierGuard,
    IsaWitness.ModelIface.Decode.SimdRouting.Guard.test,
    Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h1, h2, h3⟩
  have ext : ∀ (lo len : Nat) (k : BitVec len), BitVec.extractLsb' lo len
      (Forms.VectorLogical.FmovImmediate.encode x) = k →
      ∀ j, (hj : j < len) → (hlo : lo + j < 32) → ((Forms.VectorLogical.FmovImmediate.encode
      x))[lo + j]'hlo = k[j]'hj :=
    fun lo len k hk j hj hlo => by
      have := congrArg (fun v => v.getLsbD j) hk
      have hjb : (j <b len) = true := decide_eq_true hj
      rw [BitVec.getLsbD_extractLsb', hjb, Bool.true_and, BitVec.getLsbD_eq_getElem,
        BitVec.getLsbD_eq_getElem] at this
      exact this
  have h13 : (Forms.VectorLogical.FmovImmediate.encode x)[13] = true := by
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode, ← BitVec.getLsbD_eq_getElem,
      BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h14 : (Forms.VectorLogical.FmovImmediate.encode x)[14] = true := by
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode, ← BitVec.getLsbD_eq_getElem,
      BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h15 : (Forms.VectorLogical.FmovImmediate.encode x)[15] = true := by
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode, ← BitVec.getLsbD_eq_getElem,
      BitVec.getLsbD_append]
    simp (config := {decide := true})
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 10 3 5#3 h3 0 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 10 3 5#3 h3 1 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 10 3 5#3 h3 2 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using h13
  rcases i with _ | i
  · simpa (config := {decide := true}) using h14
  rcases i with _ | i
  · simpa (config := {decide := true}) using h15
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 480#11 h2 0 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 480#11 h2 1 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 480#11 h2 2 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 480#11 h2 3 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 480#11 h2 4 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 480#11 h2 5 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 480#11 h2 6 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 480#11 h2 7 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 480#11 h2 8 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 480#11 h2 9 (by omega) (by omega)
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 19 11 480#11 h2 10 (by omega) (by omega)
  rcases i with _ | i
  · simp (config := {decide := true})
  rcases i with _ | i
  · simpa (config := {decide := true}) using ext 31 1 0#1 h1 0 (by omega) (by omega)
  omega

public theorem step_Not : Forms.VectorLogical.Not.data.Step := by
  intro c hcase real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Not.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Not.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Not.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Not.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Not.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Not.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : (IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
      Forms.VectorLogical.Not.sites Forms.VectorLogical.Not.dst
      Forms.VectorLogical.Not.value Forms.VectorLogical.Not.value_reads).prog x =
      IsaWitness.Std.VectorResult.prog VectorLogicalNot.notSites ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorLogicalNot.notValue (x.q == 1#1) ⟨x.rn.toNat, x.rn.isLt⟩) :=
    vectorResult_prog_eq _ _ (fun _ => rfl)
  rcases bti_split hcase hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorLogicalNot.step_not x.q x.rn x.rd
      (Forms.VectorLogical.Not.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrn hrd
  · rw [caseOn_eq hp]
    exact VectorLogicalNot.step_not x.q x.rn x.rd
      (Forms.VectorLogical.Not.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrn hrd

public theorem step_BicImm : Forms.VectorLogical.BicImm.data.Step := by
  intro c hcase real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicImm.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have ha : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicImm.encode x) 18 1 = x.a := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicImm.encode x) 17 1 = x.b := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hc : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicImm.encode x) 16 1 = x.c := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicImm.encode x) 12 4 = x.mode_hi +++ 1#1 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicImm.encode x) 9 1 = x.d := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have he : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicImm.encode x) 8 1 = x.e := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hf : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicImm.encode x) 7 1 = x.f := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hg : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicImm.encode x) 6 1 = x.g := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicImm.encode x) 5 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicImm.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorLogical.BicImm.exec.prog x =
      VectorLogicalImm.immProg 1#1 x.q (x.mode_hi +++ 1#1)
        (x.a +++ x.b +++ x.c +++ x.d +++ x.e +++ x.f +++ x.g +++ x.h)
        ⟨x.rd.toNat, x.rd.isLt⟩ :=
    immProg_eq 1#1 x.q (x.mode_hi +++ 1#1) _ _
  rcases fieldReadyBti_split hcase x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]
    exact VectorLogicalImm.step_bicImm x.q x.a x.b x.c x.d x.e x.f x.g x.h x.mode_hi x.rd
      (Forms.VectorLogical.BicImm.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
      hq ha hb hc hmh hd he hf hg hh hrd
  · rw [hcprog, caseOn_eq hp]
    exact VectorLogicalImm.step_bicImm x.q x.a x.b x.c x.d x.e x.f x.g x.h x.mode_hi x.rd
      (Forms.VectorLogical.BicImm.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
      hq ha hb hc hmh hd he hf hg hh hrd

public theorem step_OrrImm : Forms.VectorLogical.OrrImm.data.Step := by
  intro c hcase real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrImm.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have ha : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrImm.encode x) 18 1 = x.a := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrImm.encode x) 17 1 = x.b := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hc : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrImm.encode x) 16 1 = x.c := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrImm.encode x) 12 4 = x.mode_hi +++ 1#1 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrImm.encode x) 9 1 = x.d := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have he : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrImm.encode x) 8 1 = x.e := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hf : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrImm.encode x) 7 1 = x.f := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hg : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrImm.encode x) 6 1 = x.g := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrImm.encode x) 5 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrImm.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrImm.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorLogical.OrrImm.exec.prog x =
      VectorLogicalImm.immProg 0#1 x.q (x.mode_hi +++ 1#1)
        (x.a +++ x.b +++ x.c +++ x.d +++ x.e +++ x.f +++ x.g +++ x.h)
        ⟨x.rd.toNat, x.rd.isLt⟩ :=
    immProg_eq 0#1 x.q (x.mode_hi +++ 1#1) _ _
  rcases fieldReadyBti_split hcase x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]
    exact VectorLogicalImm.step_orrImm x.q x.a x.b x.c x.d x.e x.f x.g x.h x.mode_hi x.rd
      (Forms.VectorLogical.OrrImm.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
      hq ha hb hc hmh hd he hf hg hh hrd
  · rw [hcprog, caseOn_eq hp]
    exact VectorLogicalImm.step_orrImm x.q x.a x.b x.c x.d x.e x.f x.g x.h x.mode_hi x.rd
      (Forms.VectorLogical.OrrImm.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
      hq ha hb hc hmh hd he hf hg hh hrd

public theorem step_Mvni : Forms.VectorLogical.Mvni.data.Step := by
  intro c hcase real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Mvni.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Mvni.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have ha : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Mvni.encode x) 18 1 = x.a := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Mvni.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Mvni.encode x) 17 1 = x.b := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Mvni.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hc : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Mvni.encode x) 16 1 = x.c := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Mvni.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hcm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Mvni.encode x) 12 4 = x.mode_hi +++ x.mode_lo := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Mvni.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Mvni.encode x) 9 1 = x.d := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Mvni.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have he : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Mvni.encode x) 8 1 = x.e := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Mvni.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hf : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Mvni.encode x) 7 1 = x.f := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Mvni.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hg : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Mvni.encode x) 6 1 = x.g := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Mvni.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Mvni.encode x) 5 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Mvni.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Mvni.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Mvni.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorLogical.Mvni.exec.prog x =
      VectorLogicalImm.immProg 1#1 x.q (x.mode_hi +++ x.mode_lo)
        (x.a +++ x.b +++ x.c +++ x.d +++ x.e +++ x.f +++ x.g +++ x.h)
        ⟨x.rd.toNat, x.rd.isLt⟩ :=
    immProg_eq 1#1 x.q (x.mode_hi +++ x.mode_lo) _ _
  rcases fieldReadyBti_split hcase x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]
    exact VectorLogicalImm.step_mvni x.q x.a x.b x.c x.d x.e x.f x.g x.h
      (x.mode_hi +++ x.mode_lo) x.rd (Forms.VectorLogical.Mvni.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
      hq ha hb hc hcm hd he hf hg hh hrd
  · rw [hcprog, caseOn_eq hp]
    exact VectorLogicalImm.step_mvni x.q x.a x.b x.c x.d x.e x.f x.g x.h
      (x.mode_hi +++ x.mode_lo) x.rd (Forms.VectorLogical.Mvni.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
      hq ha hb hc hcm hd he hf hg hh hrd

public theorem step_Movi : Forms.VectorLogical.Movi.data.Step := by
  intro c hcase real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Movi.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Movi.encode, Forms.VectorLogical.Movi.Unrestricted.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hop : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Movi.encode x) 29 1 = x.op := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Movi.encode, Forms.VectorLogical.Movi.Unrestricted.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have ha : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Movi.encode x) 18 1 = x.a := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Movi.encode, Forms.VectorLogical.Movi.Unrestricted.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Movi.encode x) 17 1 = x.b := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Movi.encode, Forms.VectorLogical.Movi.Unrestricted.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hc : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Movi.encode x) 16 1 = x.c := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Movi.encode, Forms.VectorLogical.Movi.Unrestricted.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hcm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Movi.encode x) 12 4 = x.mode_hi +++ x.mode_lo := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Movi.encode, Forms.VectorLogical.Movi.Unrestricted.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Movi.encode x) 9 1 = x.d := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Movi.encode, Forms.VectorLogical.Movi.Unrestricted.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have he : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Movi.encode x) 8 1 = x.e := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Movi.encode, Forms.VectorLogical.Movi.Unrestricted.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hf : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Movi.encode x) 7 1 = x.f := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Movi.encode, Forms.VectorLogical.Movi.Unrestricted.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hg : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Movi.encode x) 6 1 = x.g := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Movi.encode, Forms.VectorLogical.Movi.Unrestricted.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Movi.encode x) 5 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Movi.encode, Forms.VectorLogical.Movi.Unrestricted.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Movi.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Movi.encode, Forms.VectorLogical.Movi.Unrestricted.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hres : VectorLogicalImm.bicImmGuard.test (Forms.VectorLogical.Movi.encode x) = false :=
    guard_false_of_ne _ _ _ _ (bicImmGuard_implies _) x.property
  have hp : Forms.VectorLogical.Movi.exec.prog x =
      VectorLogicalImm.immProg x.op x.q (x.mode_hi +++ x.mode_lo)
        (x.a +++ x.b +++ x.c +++ x.d +++ x.e +++ x.f +++ x.g +++ x.h)
        ⟨x.rd.toNat, x.rd.isLt⟩ :=
    immProg_eq x.op x.q (x.mode_hi +++ x.mode_lo) _ _
  rcases fieldReadyBti_split hcase x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]
    exact VectorLogicalImm.step_movi x.q x.op x.a x.b x.c x.d x.e x.f x.g x.h
      (x.mode_hi +++ x.mode_lo) x.rd (Forms.VectorLogical.Movi.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hres
      hq hop ha hb hc hcm hd he hf hg hh hrd
  · rw [hcprog, caseOn_eq hp]
    exact VectorLogicalImm.step_movi x.q x.op x.a x.b x.c x.d x.e x.f x.g x.h
      (x.mode_hi +++ x.mode_lo) x.rd (Forms.VectorLogical.Movi.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hres
      hq hop ha hb hc hcm hd he hf hg hh hrd

public theorem step_FmovHalfImmediate : Forms.VectorLogical.FmovHalfImmediate.data.Step := by
  intro c hcase real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovHalfImmediate.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovHalfImmediate.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have ha : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovHalfImmediate.encode x) 18 1 = x.a := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovHalfImmediate.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovHalfImmediate.encode x) 17 1 = x.b := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovHalfImmediate.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hc : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovHalfImmediate.encode x) 16 1 = x.c := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovHalfImmediate.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovHalfImmediate.encode x) 9 1 = x.d := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovHalfImmediate.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have he : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovHalfImmediate.encode x) 8 1 = x.e := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovHalfImmediate.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hf : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovHalfImmediate.encode x) 7 1 = x.f := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovHalfImmediate.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hg : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovHalfImmediate.encode x) 6 1 = x.g := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovHalfImmediate.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovHalfImmediate.encode x) 5 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovHalfImmediate.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovHalfImmediate.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovHalfImmediate.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases realEod_split hcase hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · exact VectorLogicalFmovUshl.step_fmov_half x.q x.a x.b x.c x.d x.e x.f x.g x.h x.rd
      (Forms.VectorLogical.FmovHalfImmediate.encode x) pc s false ready (ready.seeGe _ rfl) hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
      hq ha hb hc hd he hf hg hh hrd
  · exact VectorLogicalFmovUshl.step_fmov_half x.q x.a x.b x.c x.d x.e x.f x.g x.h x.rd
      (Forms.VectorLogical.FmovHalfImmediate.encode x) pc s true ready (ready.seeGe _ rfl) hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
      hq ha hb hc hd he hf hg hh hrd

public theorem step_FmovImmediate : Forms.VectorLogical.FmovImmediate.data.Step := by
  intro c hcase real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovImmediate.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hop : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovImmediate.encode x) 29 1 = x.op := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have ha : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovImmediate.encode x) 18 1 = x.a := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovImmediate.encode x) 17 1 = x.b := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hc : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovImmediate.encode x) 16 1 = x.c := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovImmediate.encode x) 9 1 = x.d := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have he : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovImmediate.encode x) 8 1 = x.e := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hf : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovImmediate.encode x) 7 1 = x.f := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hg : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovImmediate.encode x) 6 1 = x.g := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovImmediate.encode x) 5 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.FmovImmediate.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.FmovImmediate.encode,
      Forms.VectorLogical.FmovImmediate.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrej : IsaWitness.ModelIface.Decode.SimdRouting.Rejects
      (Forms.VectorLogical.FmovImmediate.encode x)
      [VectorLogicalFmovUshl.fmovEarlierGuard] := by
    intro g hg
    rcases List.mem_singleton.1 hg with rfl
    exact guard_false_of_ne _ _ _ _ (fmovEarlierGuard_implies x) x.property
  rcases realEod_split hcase hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · exact VectorLogicalFmovUshl.step_fmov_imm x.q x.op x.a x.b x.c x.d x.e x.f x.g x.h x.rd
      (Forms.VectorLogical.FmovImmediate.encode x) pc s false ready (ready.seeGe _ rfl) hrej hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
      hq hop ha hb hc hd he hf hg hh hrd
  · exact VectorLogicalFmovUshl.step_fmov_imm x.q x.op x.a x.b x.c x.d x.e x.f x.g x.h x.rd
      (Forms.VectorLogical.FmovImmediate.encode x) pc s true ready (ready.seeGe _ rfl) hrej hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
      hq hop ha hb hc hd he hf hg hh hrd

end IsaWitness.Release.FormsStep.VectorLogicalImm
