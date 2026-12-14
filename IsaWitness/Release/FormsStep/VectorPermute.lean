/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorKit

/-! # Release.FormsStep.VectorPermute: `FormData.Step` for all 7 VectorPermute forms (D1080) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorPermute
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit

private def toMode : IsaWitness.Forms.Impl.Forms.VectorPermute.Mode → VectorPermute.Mode
  | .transpose => .transpose
  | .unzip => .unzip
  | .zip => .zip

private def toLayout {wide : Bool} :
    IsaWitness.Forms.Impl.Forms.VectorPermute.Layout wide → VectorPermute.Layout wide
  | .byte w => .byte w
  | .half w => .half w
  | .word w => .word w
  | .doubleword => .doubleword

private theorem permValue_eq {wide : Bool}
    (mode : IsaWitness.Forms.Impl.Forms.VectorPermute.Mode)
    (l : IsaWitness.Forms.Impl.Forms.VectorPermute.Layout wide)
    (high : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorPermute.value mode l high n m r =
    VectorPermute.permValue (toMode mode) (toLayout l) high n m r := by
  cases mode <;> cases l <;> (
    unfold IsaWitness.Forms.Impl.Forms.VectorPermute.value
      IsaWitness.Forms.Impl.Forms.VectorPermute.math
      IsaWitness.Forms.Impl.Forms.VectorPermute.packed
      VectorPermute.permValue VectorPermute.math VectorPermute.packed
    exact list_foldl_congr (fun acc j => by
      rw [vectorLanes_insert_eq]
      exact congrArg (IsaWitness.Std.VectorLanes.insert acc j _) rfl) _ _)

private theorem layout_eq (size : BitVec 2) (wide : Bool) :
    (IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding size wide).map toLayout =
    VectorPermute.Layout.fromEncoding size wide := by
  cases wide <;> rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rfl

private theorem permProg_eq (mode : IsaWitness.Forms.Impl.Forms.VectorPermute.Mode)
    (high : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32)
    (sites : List Nat) (hs : sites = VectorPermute.sites (toMode mode))
    (res : IsaWitness.ModelIface.Model.Regs → BitVec (VectorLogical.dataSize (q == 1#1)))
    (hres : ∀ l, IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding size (q == 1#1) =
        some l → ∀ r, res r = IsaWitness.Forms.Impl.Forms.VectorPermute.value mode l high n m r) :
    (if (IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding size (q == 1#1)).isSome
     then IsaWitness.Forms.Impl.VectorResult.prog sites d res
     else Prog.raise (fun _ => .Error_Undefined ())) =
    VectorPermute.permProg (toMode mode) high size q d n m := by
  subst hs
  have hl := layout_eq size (q == 1#1)
  unfold VectorPermute.permProg VectorPermute.permResult
  rw [← hl]
  cases h : IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding size (q == 1#1) with
  | none => rfl
  | some l =>
    simp only [Option.isSome, Option.map]
    exact vectorResult_prog_eq _ _ (fun r => by
      rw [hres l h r]; exact permValue_eq mode l high n m r)

public theorem step_Ext : Forms.VectorPermute.Ext.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Ext.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Ext.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Ext.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Ext.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himm4 : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Ext.encode x) 11 4 = x.imm4 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Ext.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Ext.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Ext.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Ext.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Ext.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorPermute.Ext.exec.prog x =
      VectorPermuteExt.extProg x.q x.imm4 ⟨x.rd.toNat, x.rd.isLt⟩
        ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    dsimp only [Forms.VectorPermute.Ext.exec, Forms.VectorPermute.Ext.execution,
      IsaWitness.Forms.Impl.VectorResult.sizedExecSpec, VectorPermuteExt.extProg]
    by_cases h : VectorPermuteExt.extInRange x.q x.imm4 = true
    · have h' : Forms.VectorPermute.Ext.inRange x = true := h
      simp only [h, h', ↓reduceIte]
      exact vectorResult_prog_eq _ _ (fun _ => rfl)
    · have h' : Forms.VectorPermute.Ext.inRange x ≠ true := h
      simp only [h, h']; rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · have h := VectorPermuteExt.step_ext x.q x.rm x.imm4 x.rn x.rd
      (Forms.VectorPermute.Ext.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm himm4 hrn hrd
    rw [caseOff_eq hp]; exact h
  · have h := VectorPermuteExt.step_ext x.q x.rm x.imm4 x.rn x.rd
      (Forms.VectorPermute.Ext.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm himm4 hrn hrd
    rw [caseOn_eq hp]; exact h

public theorem step_Trn1 : Forms.VectorPermute.Trn1.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Trn1.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Trn1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsz : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Trn1.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Trn1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Trn1.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Trn1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Trn1.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Trn1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Trn1.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Trn1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorPermute.Trn1.exec.prog x =
      VectorPermute.permProg .transpose false x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    dsimp only [Forms.VectorPermute.Trn1.exec, Forms.VectorPermute.Trn1.execution,
      IsaWitness.Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorPermute.Trn1.result,
      Forms.VectorPermute.Trn1.geometry, Forms.VectorPermute.Trn1.wide,
      Forms.VectorPermute.Trn1.sites, Forms.VectorPermute.Trn1.dst,
      Forms.VectorPermute.Trn1.srcN, Forms.VectorPermute.Trn1.srcM]
    exact permProg_eq .transpose false x.size x.q _ _ _ _ rfl _ (fun l hl r => by
      simp only [Forms.VectorPermute.Trn1.result, Forms.VectorPermute.Trn1.geometry,
        Forms.VectorPermute.Trn1.wide, hl]; rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · have h := VectorPermute.step_trn1 x.q x.size x.rm x.rn x.rd
      (Forms.VectorPermute.Trn1.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
    rw [caseOff_eq hp]; exact h
  · have h := VectorPermute.step_trn1 x.q x.size x.rm x.rn x.rd
      (Forms.VectorPermute.Trn1.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
    rw [caseOn_eq hp]; exact h

public theorem step_Trn2 : Forms.VectorPermute.Trn2.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Trn2.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Trn2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsz : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Trn2.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Trn2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Trn2.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Trn2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Trn2.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Trn2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Trn2.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Trn2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorPermute.Trn2.exec.prog x =
      VectorPermute.permProg .transpose true x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    dsimp only [Forms.VectorPermute.Trn2.exec, Forms.VectorPermute.Trn2.execution,
      IsaWitness.Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorPermute.Trn2.result,
      Forms.VectorPermute.Trn2.geometry, Forms.VectorPermute.Trn2.wide,
      Forms.VectorPermute.Trn2.sites, Forms.VectorPermute.Trn2.dst,
      Forms.VectorPermute.Trn2.srcN, Forms.VectorPermute.Trn2.srcM]
    exact permProg_eq .transpose true x.size x.q _ _ _ _ rfl _ (fun l hl r => by
      simp only [Forms.VectorPermute.Trn2.result, Forms.VectorPermute.Trn2.geometry,
        Forms.VectorPermute.Trn2.wide, hl]; rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · have h := VectorPermute.step_trn2 x.q x.size x.rm x.rn x.rd
      (Forms.VectorPermute.Trn2.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
    rw [caseOff_eq hp]; exact h
  · have h := VectorPermute.step_trn2 x.q x.size x.rm x.rn x.rd
      (Forms.VectorPermute.Trn2.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
    rw [caseOn_eq hp]; exact h

public theorem step_Uzp1 : Forms.VectorPermute.Uzp1.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Uzp1.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Uzp1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsz : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Uzp1.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Uzp1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Uzp1.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Uzp1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Uzp1.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Uzp1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Uzp1.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Uzp1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorPermute.Uzp1.exec.prog x =
      VectorPermute.permProg .unzip false x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    dsimp only [Forms.VectorPermute.Uzp1.exec, Forms.VectorPermute.Uzp1.execution,
      IsaWitness.Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorPermute.Uzp1.result,
      Forms.VectorPermute.Uzp1.geometry, Forms.VectorPermute.Uzp1.wide,
      Forms.VectorPermute.Uzp1.sites, Forms.VectorPermute.Uzp1.dst,
      Forms.VectorPermute.Uzp1.srcN, Forms.VectorPermute.Uzp1.srcM]
    exact permProg_eq .unzip false x.size x.q _ _ _ _ rfl _ (fun l hl r => by
      simp only [Forms.VectorPermute.Uzp1.result, Forms.VectorPermute.Uzp1.geometry,
        Forms.VectorPermute.Uzp1.wide, hl]; rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · have h := VectorPermute.step_uzp1 x.q x.size x.rm x.rn x.rd
      (Forms.VectorPermute.Uzp1.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
    rw [caseOff_eq hp]; exact h
  · have h := VectorPermute.step_uzp1 x.q x.size x.rm x.rn x.rd
      (Forms.VectorPermute.Uzp1.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
    rw [caseOn_eq hp]; exact h

public theorem step_Uzp2 : Forms.VectorPermute.Uzp2.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Uzp2.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Uzp2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsz : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Uzp2.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Uzp2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Uzp2.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Uzp2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Uzp2.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Uzp2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Uzp2.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Uzp2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorPermute.Uzp2.exec.prog x =
      VectorPermute.permProg .unzip true x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    dsimp only [Forms.VectorPermute.Uzp2.exec, Forms.VectorPermute.Uzp2.execution,
      IsaWitness.Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorPermute.Uzp2.result,
      Forms.VectorPermute.Uzp2.geometry, Forms.VectorPermute.Uzp2.wide,
      Forms.VectorPermute.Uzp2.sites, Forms.VectorPermute.Uzp2.dst,
      Forms.VectorPermute.Uzp2.srcN, Forms.VectorPermute.Uzp2.srcM]
    exact permProg_eq .unzip true x.size x.q _ _ _ _ rfl _ (fun l hl r => by
      simp only [Forms.VectorPermute.Uzp2.result, Forms.VectorPermute.Uzp2.geometry,
        Forms.VectorPermute.Uzp2.wide, hl]; rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · have h := VectorPermute.step_uzp2 x.q x.size x.rm x.rn x.rd
      (Forms.VectorPermute.Uzp2.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
    rw [caseOff_eq hp]; exact h
  · have h := VectorPermute.step_uzp2 x.q x.size x.rm x.rn x.rd
      (Forms.VectorPermute.Uzp2.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
    rw [caseOn_eq hp]; exact h

public theorem step_Zip1 : Forms.VectorPermute.Zip1.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Zip1.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Zip1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsz : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Zip1.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Zip1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Zip1.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Zip1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Zip1.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Zip1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Zip1.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Zip1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorPermute.Zip1.exec.prog x =
      VectorPermute.permProg .zip false x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    dsimp only [Forms.VectorPermute.Zip1.exec, Forms.VectorPermute.Zip1.execution,
      IsaWitness.Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorPermute.Zip1.result,
      Forms.VectorPermute.Zip1.geometry, Forms.VectorPermute.Zip1.wide,
      Forms.VectorPermute.Zip1.sites, Forms.VectorPermute.Zip1.dst,
      Forms.VectorPermute.Zip1.srcN, Forms.VectorPermute.Zip1.srcM]
    exact permProg_eq .zip false x.size x.q _ _ _ _ rfl _ (fun l hl r => by
      simp only [Forms.VectorPermute.Zip1.result, Forms.VectorPermute.Zip1.geometry,
        Forms.VectorPermute.Zip1.wide, hl]; rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · have h := VectorPermute.step_zip1 x.q x.size x.rm x.rn x.rd
      (Forms.VectorPermute.Zip1.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
    rw [caseOff_eq hp]; exact h
  · have h := VectorPermute.step_zip1 x.q x.size x.rm x.rn x.rd
      (Forms.VectorPermute.Zip1.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
    rw [caseOn_eq hp]; exact h

public theorem step_Zip2 : Forms.VectorPermute.Zip2.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Zip2.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Zip2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsz : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Zip2.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Zip2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Zip2.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Zip2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Zip2.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Zip2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorPermute.Zip2.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorPermute.Zip2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorPermute.Zip2.exec.prog x =
      VectorPermute.permProg .zip true x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    dsimp only [Forms.VectorPermute.Zip2.exec, Forms.VectorPermute.Zip2.execution,
      IsaWitness.Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorPermute.Zip2.result,
      Forms.VectorPermute.Zip2.geometry, Forms.VectorPermute.Zip2.wide,
      Forms.VectorPermute.Zip2.sites, Forms.VectorPermute.Zip2.dst,
      Forms.VectorPermute.Zip2.srcN, Forms.VectorPermute.Zip2.srcM]
    exact permProg_eq .zip true x.size x.q _ _ _ _ rfl _ (fun l hl r => by
      simp only [Forms.VectorPermute.Zip2.result, Forms.VectorPermute.Zip2.geometry,
        Forms.VectorPermute.Zip2.wide, hl]; rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · have h := VectorPermute.step_zip2 x.q x.size x.rm x.rn x.rd
      (Forms.VectorPermute.Zip2.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
    rw [caseOff_eq hp]; exact h
  · have h := VectorPermute.step_zip2 x.q x.size x.rm x.rn x.rd
      (Forms.VectorPermute.Zip2.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrm hrn hrd
    rw [caseOn_eq hp]; exact h

end IsaWitness.Release.FormsStep.VectorPermute
