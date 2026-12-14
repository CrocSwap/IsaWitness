/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithWave3Kit
public import IsaWitness.Release.FormsStep.VectorArithReduceDispKit

/-! # Release.FormsStep.VectorArithShiftNarrow:
    `FormData.Step` for `Shrn` and `Rshrn` (D1100 Wave 3 Batch 2) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithShiftNarrow
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit
open IsaWitness.Release.FormsStep.VectorArithWave3Kit
open IsaWitness.Release.FormsStep.VectorArithReduceDispKit
open Wave3Bridges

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

private theorem rightNarrow_value_eq (l : Forms.VectorPermute.Layout false)
    (sh : Forms.VectorArithmetic.RightNarrow.Shift) (rnd high : Bool)
    (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.RightNarrow.valueWithRounding l sh rnd high d n r =
      VectorArithShiftLeftKernel.RightNarrow.valueWithRounding (toLayout l) sh rnd high d n r := by
  unfold Forms.VectorArithmetic.RightNarrow.valueWithRounding
    VectorArithShiftLeftKernel.RightNarrow.valueWithRounding
  rw [partsWrite_eq]
  congr 1
  unfold Forms.VectorArithmetic.RightNarrow.packedResult
    VectorArithShiftLeftKernel.RightNarrow.packedResult
  cases l <;> rfl

private theorem shrn_selected_eq (immh : BitVec 4) (hnz : immh ≠ 0#4) :
    (Forms.VectorArithmetic.Shrn.selected immh).map toLayout =
      VectorArithShiftLeftKernel.immhNarrowLayout immh := by
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hnz
  all_goals rfl

private theorem rshrn_selected_eq (immh : BitVec 4) (hnz : immh ≠ 0#4) :
    (Forms.VectorArithmetic.Rshrn.selected immh).map toLayout =
      VectorArithShiftLeftKernel.immhNarrowLayout immh := by
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hnz
  all_goals rfl

private theorem shrn_amount_eq (immh : BitVec 4) (immb : BitVec 3) :
    (Forms.VectorArithmetic.Shrn.amount immh immb).val =
      (VectorArithShiftLeftKernel.narrowShift immh immb).val := by
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases bit3_cases immb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem rshrn_amount_eq (immh : BitVec 4) (immb : BitVec 3) :
    (Forms.VectorArithmetic.Rshrn.amount immh immb).val =
      (VectorArithShiftLeftKernel.narrowShift immh immb).val := by
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases bit3_cases immb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem step_Shrn : Forms.VectorArithmetic.Shrn.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Shrn.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Shrn.encode, Forms.VectorArithmetic.Shrn.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Shrn.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Shrn.encode, Forms.VectorArithmetic.Shrn.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Shrn.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Shrn.encode, Forms.VectorArithmetic.Shrn.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Shrn.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Shrn.encode, Forms.VectorArithmetic.Shrn.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Shrn.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Shrn.encode, Forms.VectorArithmetic.Shrn.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hnz : x.immh ≠ 0#4 := fun h0 => x.property (by
    have h0' : x.val.immh = 0#4 := h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Shrn.Raw.encode, h0',
      BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega)
  have hp : Forms.VectorArithmetic.Shrn.exec.prog x =
      VectorArithShiftNarrow.shrnProg false x.immh x.immb x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    have hg := shrn_selected_eq x.immh hnz
    have ha : Forms.VectorArithmetic.Shrn.amount x.immh x.immb =
        VectorArithShiftLeftKernel.narrowShift x.immh x.immb :=
      Subtype.ext (shrn_amount_eq x.immh x.immb)
    dsimp only [Forms.VectorArithmetic.Shrn.exec, Forms.VectorArithmetic.PairSpec.exec,
      Forms.VectorArithmetic.Shrn.high, Forms.VectorArithmetic.Shrn.dst,
      Forms.VectorArithmetic.Shrn.src, VectorArithShiftNarrow.shrnProg]
    rw [← hg]
    cases hs : Forms.VectorArithmetic.Shrn.selected x.immh with
    | none => rfl
    | some l =>
      simp only [Option.map]
      exact vectorResult_prog_eq _ ⟨x.rd.toNat, x.rd.isLt⟩ (fun r => by
        dsimp only [Forms.VectorArithmetic.RightNarrow.value]
        rw [ha]; exact rightNarrow_value_eq l _ false (x.q == 1#1)
          ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ r)
  rcases fieldReadyBti_split hc x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]
    exact VectorArithShiftNarrow.step_shrn x.q x.immh x.immb x.rn x.rd _ pc s false ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz
  · rw [hcprog, caseOn_eq hp]
    exact VectorArithShiftNarrow.step_shrn x.q x.immh x.immb x.rn x.rd _ pc s true ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz

public theorem step_Rshrn : Forms.VectorArithmetic.Rshrn.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Rshrn.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Rshrn.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Rshrn.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Rshrn.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Rshrn.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Rshrn.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Rshrn.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Rshrn.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Rshrn.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Rshrn.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  by_cases hz : x.immh = 0#4
  · have hbeq : (x.immh == 0#4) = true := by simp [hz]
    rcases eod_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
    · have h := VectorArithShiftNarrow.step_rshrn x.q x.immh x.immb x.rn x.rd _ pc s false ready
        hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd
      dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
        Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
        Forms.VectorArithmetic.Rshrn.body]
      simp only [hz, ↓reduceIte]
      simpa only [hbeq, ↓reduceIte] using h
    · have h := VectorArithShiftNarrow.step_rshrn x.q x.immh x.immb x.rn x.rd _ pc s true ready
        hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd
      dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
        Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
        Forms.VectorArithmetic.Rshrn.body]
      simp only [hz, ↓reduceIte]
      simpa only [hbeq, ↓reduceIte] using h
  · have hbeq : (x.immh == 0#4) = false := beq_false_of_ne hz
    have hp : Forms.VectorArithmetic.Rshrn.exec.prog x =
        VectorArithShiftNarrow.shrnProg true x.immh x.immb x.q
          ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
      have hg := rshrn_selected_eq x.immh hz
      have ha : Forms.VectorArithmetic.Rshrn.amount x.immh x.immb =
          VectorArithShiftLeftKernel.narrowShift x.immh x.immb :=
        Subtype.ext (rshrn_amount_eq x.immh x.immb)
      dsimp only [Forms.VectorArithmetic.Rshrn.exec, Forms.VectorArithmetic.PairSpec.exec,
        Forms.VectorArithmetic.Rshrn.high, Forms.VectorArithmetic.Rshrn.dst,
        Forms.VectorArithmetic.Rshrn.src, VectorArithShiftNarrow.shrnProg]
      rw [← hg]
      cases hs : Forms.VectorArithmetic.Rshrn.selected x.immh with
      | none => rfl
      | some l =>
        simp only [Option.map]
        exact vectorResult_prog_eq _ ⟨x.rd.toNat, x.rd.isLt⟩ (fun r => by
          rw [ha]; exact rightNarrow_value_eq l _ true (x.q == 1#1)
            ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ r)
    rcases eod_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
    · have h := VectorArithShiftNarrow.step_rshrn x.q x.immh x.immb x.rn x.rd _ pc s false ready
        hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd
      dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
        Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
        Forms.VectorArithmetic.Rshrn.body]
      simp only [hz, ↓reduceIte, hp]
      dsimp only [Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall]
      simpa only [hbeq, Bool.false_eq_true, ↓reduceIte, Std.BtiStep.bumps, List.foldr,
        Std.EodCases.eodW, Std.EodCases.bteCall] using h
    · have h := VectorArithShiftNarrow.step_rshrn x.q x.immh x.immb x.rn x.rd _ pc s true ready
        hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd
      dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
        Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
        Forms.VectorArithmetic.Rshrn.body]
      simp only [hz, ↓reduceIte, hp]
      dsimp only [Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall]
      simpa only [hbeq, Bool.false_eq_true, ↓reduceIte, Std.BtiStep.bumps, List.foldr,
        Std.EodCases.eodW, Std.EodCases.bteCall] using h

end IsaWitness.Release.FormsStep.VectorArithShiftNarrow
