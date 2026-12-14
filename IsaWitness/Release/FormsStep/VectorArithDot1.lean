/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithWave3Kit

/-! # Release.FormsStep.VectorArithDot1:
    `FormData.Step` for `SdotVector`, `UdotVector`, `SdotElement`, `UdotElement` (D1100) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithDot1
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit
open IsaWitness.Release.FormsStep.VectorArithWave3Kit

private theorem eod_split {F : Type} {D : Bool → F → Prog} {see : Int} {occs : List Nat}
    {c : Case F} {r : IsaWitness.ModelIface.Model.Regs}
    (hc : c ∈ Forms.Impl.EodCases.cases D see occs) (hctx : c.ctx.Holds r) :
    (c = Forms.Impl.EodCases.caseB D see occs false ∧ featureAt r .FEAT_BTI = false) ∨
    (c = Forms.Impl.EodCases.caseB D see occs true ∧ featureAt r .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · left; exact ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · right; exact ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
    · cases hc

private def toDotSource :
    Forms.VectorArithmetic.DotProduct.Source → VectorArithDotKernel.DotProduct.Source
  | .uniform => .uniform
  | .indexed idx => .indexed idx

private theorem dotProgram_eq (src : Forms.VectorArithmetic.DotProduct.Source)
    (wide signed : Bool) (d n m : Fin 32) :
    Forms.VectorArithmetic.DotProduct.program src wide signed d n m =
      VectorArithDotKernel.DotProduct.program (toDotSource src) wide signed d n m := by
  cases src <;> cases wide <;> cases signed <;> rfl

private theorem checked_eq (bti : Bool) (src : Forms.VectorArithmetic.DotProduct.Source)
    (wide signed : Bool) (d n m : Fin 32) (sz : BitVec 2) :
    Forms.VectorArithmetic.checked bti src wide signed d n m sz =
      VectorArithDotForms.dotProg bti (toDotSource src) wide signed d n m sz := by
  unfold Forms.VectorArithmetic.checked VectorArithDotForms.dotProg
  unfold Forms.Impl.EodCases.eodW Forms.Impl.EodCases.bteCall
    Std.EodCases.eodW Std.EodCases.bteCall
    Forms.Impl.SimdAccess.testRegs Std.SimdAccess.testRegs
  rw [dotProgram_eq]

public theorem step_SdotVector : Forms.VectorArithmetic.SdotVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SdotVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsz : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SdotVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SdotVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SdotVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SdotVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases eod_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.SdotVector.body, Forms.VectorArithmetic.SdotVector.source,
      Forms.VectorArithmetic.SdotVector.dst, Forms.VectorArithmetic.SdotVector.src1,
      Forms.VectorArithmetic.SdotVector.src2, Forms.VectorArithmetic.reg]
    rw [checked_eq]
    exact VectorArithDotForms.step_sdot_vec x.q x.size x.rm x.rn x.rd _ pc s false ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.SdotVector.body, Forms.VectorArithmetic.SdotVector.source,
      Forms.VectorArithmetic.SdotVector.dst, Forms.VectorArithmetic.SdotVector.src1,
      Forms.VectorArithmetic.SdotVector.src2, Forms.VectorArithmetic.reg]
    rw [checked_eq]
    exact VectorArithDotForms.step_sdot_vec x.q x.size x.rm x.rn x.rd _ pc s true ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd

public theorem step_UdotVector : Forms.VectorArithmetic.UdotVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UdotVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsz : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UdotVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UdotVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UdotVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UdotVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases eod_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.UdotVector.body, Forms.VectorArithmetic.UdotVector.source,
      Forms.VectorArithmetic.UdotVector.dst, Forms.VectorArithmetic.UdotVector.src1,
      Forms.VectorArithmetic.UdotVector.src2, Forms.VectorArithmetic.reg]
    rw [checked_eq]
    exact VectorArithDotForms.step_udot_vec x.q x.size x.rm x.rn x.rd _ pc s false ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.UdotVector.body, Forms.VectorArithmetic.UdotVector.source,
      Forms.VectorArithmetic.UdotVector.dst, Forms.VectorArithmetic.UdotVector.src1,
      Forms.VectorArithmetic.UdotVector.src2, Forms.VectorArithmetic.reg]
    rw [checked_eq]
    exact VectorArithDotForms.step_udot_vec x.q x.size x.rm x.rn x.rd _ pc s true ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd

public theorem step_SdotElement : Forms.VectorArithmetic.SdotElement.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SdotElement.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsz : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SdotElement.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SdotElement.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SdotElement.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SdotElement.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SdotElement.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SdotElement.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SdotElement.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases eod_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.SdotElement.body, Forms.VectorArithmetic.SdotElement.source,
      Forms.VectorArithmetic.SdotElement.dst, Forms.VectorArithmetic.SdotElement.src1,
      Forms.VectorArithmetic.SdotElement.src2, Forms.VectorArithmetic.reg]
    rw [checked_eq]
    exact VectorArithDotForms.step_sdot_elt x.q x.size x.l x.m x.rm x.h x.rn x.rd _ pc s false
      ready hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hl hm hrm hh hrn hrd
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.SdotElement.body, Forms.VectorArithmetic.SdotElement.source,
      Forms.VectorArithmetic.SdotElement.dst, Forms.VectorArithmetic.SdotElement.src1,
      Forms.VectorArithmetic.SdotElement.src2, Forms.VectorArithmetic.reg]
    rw [checked_eq]
    exact VectorArithDotForms.step_sdot_elt x.q x.size x.l x.m x.rm x.h x.rn x.rd _ pc s true
      ready hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hl hm hrm hh hrn hrd

public theorem step_UdotElement : Forms.VectorArithmetic.UdotElement.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UdotElement.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsz : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UdotElement.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UdotElement.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UdotElement.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UdotElement.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UdotElement.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UdotElement.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UdotElement.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases eod_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.UdotElement.body, Forms.VectorArithmetic.UdotElement.source,
      Forms.VectorArithmetic.UdotElement.dst, Forms.VectorArithmetic.UdotElement.src1,
      Forms.VectorArithmetic.UdotElement.src2, Forms.VectorArithmetic.reg]
    rw [checked_eq]
    exact VectorArithDotForms.step_udot_elt x.q x.size x.l x.m x.rm x.h x.rn x.rd _ pc s false
      ready hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hl hm hrm hh hrn hrd
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.UdotElement.body, Forms.VectorArithmetic.UdotElement.source,
      Forms.VectorArithmetic.UdotElement.dst, Forms.VectorArithmetic.UdotElement.src1,
      Forms.VectorArithmetic.UdotElement.src2, Forms.VectorArithmetic.reg]
    rw [checked_eq]
    exact VectorArithDotForms.step_udot_elt x.q x.size x.l x.m x.rm x.h x.rn x.rd _ pc s true
      ready hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hl hm hrm hh hrn hrd

end IsaWitness.Release.FormsStep.VectorArithDot1
