/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithReduceDispKit

/-! # Release.FormsStep.VectorArithShiftLong:
    `FormData.Step` for 2 VectorArithmetic ShiftLong forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithShiftLong
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit
open IsaWitness.Release.FormsStep.VectorArithReduceDispKit

private theorem bit4_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨
    x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨
    x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  have hi : x.toNat < 16 := x.isLt
  have hc : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨
      x.toNat = 4 ∨ x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 ∨
      x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 11 ∨
      x.toNat = 12 ∨ x.toNat = 13 ∨ x.toNat = 14 ∨ x.toNat = 15 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    · have hx : x = BitVec.ofNat 4 x.toNat := by simp
      rw [hx, h]; decide


public theorem step_Sshll : Forms.VectorArithmetic.Sshll.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Sshll.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Sshll.encode, Forms.VectorArithmetic.Sshll.Raw.encode,
      Forms.VectorArithmetic.Sshll.Fields.q, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Sshll.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Sshll.encode, Forms.VectorArithmetic.Sshll.Raw.encode,
      Forms.VectorArithmetic.Sshll.Fields.immh, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Sshll.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Sshll.encode, Forms.VectorArithmetic.Sshll.Raw.encode,
      Forms.VectorArithmetic.Sshll.Fields.immb, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Sshll.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Sshll.encode, Forms.VectorArithmetic.Sshll.Raw.encode,
      Forms.VectorArithmetic.Sshll.Fields.rn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Sshll.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Sshll.encode, Forms.VectorArithmetic.Sshll.Raw.encode,
      Forms.VectorArithmetic.Sshll.Fields.rd, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hnz : x.immh ≠ 0#4 := by
    intro h0
    rcases x with ⟨⟨q, immh, immb, rn, rd⟩, hprop⟩
    dsimp only [Forms.VectorArithmetic.Sshll.Fields.immh] at h0
    subst h0
    apply hprop
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Sshll.Raw.encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.Sshll.exec.prog x =
      VectorArithShiftLong.sshllProg false x.immh x.immb x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨⟨q, immh, immb, rn, rd⟩, _⟩
    rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hnz
    · have hamt : Forms.VectorArithmetic.Sshll.amount (.byte false) 1#4 immb =
          VectorArithShiftLeftKernel.leftAmount 1#4 immb := by
        unfold Forms.VectorArithmetic.Sshll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width1]; rfl
      dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, Forms.VectorArithmetic.Sshll.Fields.immb,
        Forms.VectorArithmetic.Sshll.Fields.q, Forms.VectorArithmetic.Sshll.Fields.rd,
        Forms.VectorArithmetic.Sshll.Fields.rn, Forms.VectorArithmetic.Sshll.dst,
        Forms.VectorArithmetic.Sshll.src, Forms.VectorArithmetic.Sshll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 1#4 = some (.byte false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 1#4 = some (toLayout (.byte false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.byte false) _ false (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · have hamt : Forms.VectorArithmetic.Sshll.amount (.half false) 2#4 immb =
          VectorArithShiftLeftKernel.leftAmount 2#4 immb := by
        unfold Forms.VectorArithmetic.Sshll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width2]; rfl
      dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, Forms.VectorArithmetic.Sshll.Fields.immb,
        Forms.VectorArithmetic.Sshll.Fields.q, Forms.VectorArithmetic.Sshll.Fields.rd,
        Forms.VectorArithmetic.Sshll.Fields.rn, Forms.VectorArithmetic.Sshll.dst,
        Forms.VectorArithmetic.Sshll.src, Forms.VectorArithmetic.Sshll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 2#4 = some (.half false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 2#4 = some (toLayout (.half false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.half false) _ false (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · have hamt : Forms.VectorArithmetic.Sshll.amount (.half false) 3#4 immb =
          VectorArithShiftLeftKernel.leftAmount 3#4 immb := by
        unfold Forms.VectorArithmetic.Sshll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width3]; rfl
      dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, Forms.VectorArithmetic.Sshll.Fields.immb,
        Forms.VectorArithmetic.Sshll.Fields.q, Forms.VectorArithmetic.Sshll.Fields.rd,
        Forms.VectorArithmetic.Sshll.Fields.rn, Forms.VectorArithmetic.Sshll.dst,
        Forms.VectorArithmetic.Sshll.src, Forms.VectorArithmetic.Sshll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 3#4 = some (.half false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 3#4 = some (toLayout (.half false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.half false) _ false (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · have hamt : Forms.VectorArithmetic.Sshll.amount (.word false) 4#4 immb =
          VectorArithShiftLeftKernel.leftAmount 4#4 immb := by
        unfold Forms.VectorArithmetic.Sshll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width4]; rfl
      dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, Forms.VectorArithmetic.Sshll.Fields.immb,
        Forms.VectorArithmetic.Sshll.Fields.q, Forms.VectorArithmetic.Sshll.Fields.rd,
        Forms.VectorArithmetic.Sshll.Fields.rn, Forms.VectorArithmetic.Sshll.dst,
        Forms.VectorArithmetic.Sshll.src, Forms.VectorArithmetic.Sshll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 4#4 = some (.word false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 4#4 = some (toLayout (.word false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.word false) _ false (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · have hamt : Forms.VectorArithmetic.Sshll.amount (.word false) 5#4 immb =
          VectorArithShiftLeftKernel.leftAmount 5#4 immb := by
        unfold Forms.VectorArithmetic.Sshll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width5]; rfl
      dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, Forms.VectorArithmetic.Sshll.Fields.immb,
        Forms.VectorArithmetic.Sshll.Fields.q, Forms.VectorArithmetic.Sshll.Fields.rd,
        Forms.VectorArithmetic.Sshll.Fields.rn, Forms.VectorArithmetic.Sshll.dst,
        Forms.VectorArithmetic.Sshll.src, Forms.VectorArithmetic.Sshll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 5#4 = some (.word false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 5#4 = some (toLayout (.word false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.word false) _ false (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · have hamt : Forms.VectorArithmetic.Sshll.amount (.word false) 6#4 immb =
          VectorArithShiftLeftKernel.leftAmount 6#4 immb := by
        unfold Forms.VectorArithmetic.Sshll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width6]; rfl
      dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, Forms.VectorArithmetic.Sshll.Fields.immb,
        Forms.VectorArithmetic.Sshll.Fields.q, Forms.VectorArithmetic.Sshll.Fields.rd,
        Forms.VectorArithmetic.Sshll.Fields.rn, Forms.VectorArithmetic.Sshll.dst,
        Forms.VectorArithmetic.Sshll.src, Forms.VectorArithmetic.Sshll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 6#4 = some (.word false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 6#4 = some (toLayout (.word false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.word false) _ false (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · have hamt : Forms.VectorArithmetic.Sshll.amount (.word false) 7#4 immb =
          VectorArithShiftLeftKernel.leftAmount 7#4 immb := by
        unfold Forms.VectorArithmetic.Sshll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width7]; rfl
      dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, Forms.VectorArithmetic.Sshll.Fields.immb,
        Forms.VectorArithmetic.Sshll.Fields.q, Forms.VectorArithmetic.Sshll.Fields.rd,
        Forms.VectorArithmetic.Sshll.Fields.rn, Forms.VectorArithmetic.Sshll.dst,
        Forms.VectorArithmetic.Sshll.src, Forms.VectorArithmetic.Sshll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 7#4 = some (.word false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 7#4 = some (toLayout (.word false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.word false) _ false (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 8#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 8#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 9#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 9#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 10#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 10#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 11#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 11#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 12#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 12#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 13#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 13#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 14#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 14#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Sshll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Sshll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Sshll.selected 15#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 15#4 = none := rfl
      rw [hs1, hs2]
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithShiftLong.step_sshll x.q x.immh x.immb x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz
  · rw [caseOn_eq hp]
    exact VectorArithShiftLong.step_sshll x.q x.immh x.immb x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz

public theorem step_Ushll : Forms.VectorArithmetic.Ushll.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ushll.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ushll.encode, Forms.VectorArithmetic.Ushll.Raw.encode,
      Forms.VectorArithmetic.Ushll.Fields.q, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ushll.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ushll.encode, Forms.VectorArithmetic.Ushll.Raw.encode,
      Forms.VectorArithmetic.Ushll.Fields.immh, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ushll.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ushll.encode, Forms.VectorArithmetic.Ushll.Raw.encode,
      Forms.VectorArithmetic.Ushll.Fields.immb, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ushll.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ushll.encode, Forms.VectorArithmetic.Ushll.Raw.encode,
      Forms.VectorArithmetic.Ushll.Fields.rn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ushll.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ushll.encode, Forms.VectorArithmetic.Ushll.Raw.encode,
      Forms.VectorArithmetic.Ushll.Fields.rd, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hnz : x.immh ≠ 0#4 := by
    intro h0
    rcases x with ⟨⟨q, immh, immb, rn, rd⟩, hprop⟩
    dsimp only [Forms.VectorArithmetic.Ushll.Fields.immh] at h0
    subst h0
    apply hprop
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ushll.Raw.encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.Ushll.exec.prog x =
      VectorArithShiftLong.sshllProg true x.immh x.immb x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨⟨q, immh, immb, rn, rd⟩, _⟩
    rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hnz
    · have hamt : Forms.VectorArithmetic.Ushll.amount (.byte false) 1#4 immb =
          VectorArithShiftLeftKernel.leftAmount 1#4 immb := by
        unfold Forms.VectorArithmetic.Ushll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width1]; rfl
      dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, Forms.VectorArithmetic.Ushll.Fields.immb,
        Forms.VectorArithmetic.Ushll.Fields.q, Forms.VectorArithmetic.Ushll.Fields.rd,
        Forms.VectorArithmetic.Ushll.Fields.rn, Forms.VectorArithmetic.Ushll.dst,
        Forms.VectorArithmetic.Ushll.src, Forms.VectorArithmetic.Ushll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 1#4 = some (.byte false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 1#4 = some (toLayout (.byte false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.byte false) _ true (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · have hamt : Forms.VectorArithmetic.Ushll.amount (.half false) 2#4 immb =
          VectorArithShiftLeftKernel.leftAmount 2#4 immb := by
        unfold Forms.VectorArithmetic.Ushll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width2]; rfl
      dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, Forms.VectorArithmetic.Ushll.Fields.immb,
        Forms.VectorArithmetic.Ushll.Fields.q, Forms.VectorArithmetic.Ushll.Fields.rd,
        Forms.VectorArithmetic.Ushll.Fields.rn, Forms.VectorArithmetic.Ushll.dst,
        Forms.VectorArithmetic.Ushll.src, Forms.VectorArithmetic.Ushll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 2#4 = some (.half false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 2#4 = some (toLayout (.half false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.half false) _ true (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · have hamt : Forms.VectorArithmetic.Ushll.amount (.half false) 3#4 immb =
          VectorArithShiftLeftKernel.leftAmount 3#4 immb := by
        unfold Forms.VectorArithmetic.Ushll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width3]; rfl
      dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, Forms.VectorArithmetic.Ushll.Fields.immb,
        Forms.VectorArithmetic.Ushll.Fields.q, Forms.VectorArithmetic.Ushll.Fields.rd,
        Forms.VectorArithmetic.Ushll.Fields.rn, Forms.VectorArithmetic.Ushll.dst,
        Forms.VectorArithmetic.Ushll.src, Forms.VectorArithmetic.Ushll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 3#4 = some (.half false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 3#4 = some (toLayout (.half false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.half false) _ true (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · have hamt : Forms.VectorArithmetic.Ushll.amount (.word false) 4#4 immb =
          VectorArithShiftLeftKernel.leftAmount 4#4 immb := by
        unfold Forms.VectorArithmetic.Ushll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width4]; rfl
      dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, Forms.VectorArithmetic.Ushll.Fields.immb,
        Forms.VectorArithmetic.Ushll.Fields.q, Forms.VectorArithmetic.Ushll.Fields.rd,
        Forms.VectorArithmetic.Ushll.Fields.rn, Forms.VectorArithmetic.Ushll.dst,
        Forms.VectorArithmetic.Ushll.src, Forms.VectorArithmetic.Ushll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 4#4 = some (.word false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 4#4 = some (toLayout (.word false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.word false) _ true (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · have hamt : Forms.VectorArithmetic.Ushll.amount (.word false) 5#4 immb =
          VectorArithShiftLeftKernel.leftAmount 5#4 immb := by
        unfold Forms.VectorArithmetic.Ushll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width5]; rfl
      dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, Forms.VectorArithmetic.Ushll.Fields.immb,
        Forms.VectorArithmetic.Ushll.Fields.q, Forms.VectorArithmetic.Ushll.Fields.rd,
        Forms.VectorArithmetic.Ushll.Fields.rn, Forms.VectorArithmetic.Ushll.dst,
        Forms.VectorArithmetic.Ushll.src, Forms.VectorArithmetic.Ushll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 5#4 = some (.word false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 5#4 = some (toLayout (.word false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.word false) _ true (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · have hamt : Forms.VectorArithmetic.Ushll.amount (.word false) 6#4 immb =
          VectorArithShiftLeftKernel.leftAmount 6#4 immb := by
        unfold Forms.VectorArithmetic.Ushll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width6]; rfl
      dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, Forms.VectorArithmetic.Ushll.Fields.immb,
        Forms.VectorArithmetic.Ushll.Fields.q, Forms.VectorArithmetic.Ushll.Fields.rd,
        Forms.VectorArithmetic.Ushll.Fields.rn, Forms.VectorArithmetic.Ushll.dst,
        Forms.VectorArithmetic.Ushll.src, Forms.VectorArithmetic.Ushll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 6#4 = some (.word false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 6#4 = some (toLayout (.word false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.word false) _ true (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · have hamt : Forms.VectorArithmetic.Ushll.amount (.word false) 7#4 immb =
          VectorArithShiftLeftKernel.leftAmount 7#4 immb := by
        unfold Forms.VectorArithmetic.Ushll.amount VectorArithShiftLeftKernel.leftAmount
        rw [VectorArithShiftLeftKernel.width7]; rfl
      dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, Forms.VectorArithmetic.Ushll.Fields.immb,
        Forms.VectorArithmetic.Ushll.Fields.q, Forms.VectorArithmetic.Ushll.Fields.rd,
        Forms.VectorArithmetic.Ushll.Fields.rn, Forms.VectorArithmetic.Ushll.dst,
        Forms.VectorArithmetic.Ushll.src, Forms.VectorArithmetic.Ushll.high,
        VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 7#4 = some (.word false) := rfl
      have hs2 :
      VectorArithShiftLeftKernel.immhNarrowLayout 7#4 = some (toLayout (.word false)) := rfl
      rw [hs1, hs2]; dsimp only; rw [hamt]
      exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => widenShiftValue_eq (.word false) _ true (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 8#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 8#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 9#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 9#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 10#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 10#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 11#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 11#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 12#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 12#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 13#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 13#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 14#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 14#4 = none := rfl
      rw [hs1, hs2]
    · dsimp only [Forms.VectorArithmetic.Ushll.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Ushll.Fields.immh, VectorArithShiftLong.sshllProg]
      have hs1 : Forms.VectorArithmetic.Ushll.selected 15#4 = none := rfl
      have hs2 : VectorArithShiftLeftKernel.immhNarrowLayout 15#4 = none := rfl
      rw [hs1, hs2]
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithShiftLong.step_ushll x.q x.immh x.immb x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz
  · rw [caseOn_eq hp]
    exact VectorArithShiftLong.step_ushll x.q x.immh x.immb x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz


end IsaWitness.Release.FormsStep.VectorArithShiftLong
