/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.FormsStep.VectorArithWave3Kit

/-! # Release.FormsStep.VectorArithDot2:
    `FormData.Step` for `SudotElement`, `UsdotElement`, `UsdotVector` (D1100) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithDot2
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit
open IsaWitness.Release.FormsStep.VectorArithWave3Kit

private def toMixedSource :
    Forms.VectorArithmetic.MixedDotProduct.Source → VectorArithDotKernel.MixedDotProduct.Source
  | .uniform => .uniform
  | .indexed u idx => .indexed u idx

private theorem mixedValue_eq (src : Forms.VectorArithmetic.MixedDotProduct.Source)
    (wide : Bool) (d n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.MixedDotProduct.value src wide d n m r =
      VectorArithDotKernel.MixedDotProduct.value (toMixedSource src) wide d n m r := by
  cases src <;> cases wide <;> rfl

private theorem mixedSite_eq (src : Forms.VectorArithmetic.MixedDotProduct.Source) :
    src.site = (toMixedSource src).site := by
  cases src <;> rfl

private theorem eodW_test_run {form : Form} {s : State}
    (ready : UserReady form s) (bti : Bool) (hbti : featureAt s.regs .FEAT_BTI = bti)
    (p1 p2 : Prog) :
    (Prog.setRegs (fun _ r => ArmFull.Register.SEE.set form.seeIndex r) [.bInt .SEE]
        (Std.SimdAccess.testRegs (fun r => featureAt r .FEAT_I8MM)
          (Std.EodCases.eodW bti p1) (Std.EodCases.eodW bti p2))).run s =
      (Prog.setRegs (fun _ r => ArmFull.Register.SEE.set form.seeIndex r) [.bInt .SEE]
        (Std.EodCases.eodW bti
          (Prog.test (fun t => featureAt t.regs .FEAT_I8MM) p1 p2))).run s := by
  dsimp only [Prog.run, Std.SimdAccess.testRegs, bind, EStateM.bind, get, getThe,
    MonadStateOf.get, EStateM.get, set, MonadStateOf.set, EStateM.set,
    modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  have hcfg := IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
    ready form.seeIndex []
  dsimp only [BtiStep.bumpsState, List.foldl_nil] at hcfg
  let s' : State := { s with regs := ArmFull.Register.SEE.set form.seeIndex s.regs }
  have hb' : featureAt s'.regs .FEAT_BTI = bti := hbti
  change (if featureAt s'.regs .FEAT_I8MM = true then (Std.EodCases.eodW bti p1).run
      else (Std.EodCases.eodW bti p2).run) s' =
    (Std.EodCases.eodW bti (Prog.test (fun t => featureAt t.regs .FEAT_I8MM) p1 p2)).run s'
  cases hf : featureAt s'.regs .FEAT_I8MM
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts.eod_bind bti
      (Prog.test (fun t => featureAt t.regs .FEAT_I8MM) p1 p2).run p2 s' hb' hcfg.aarch64
      hcfg.aa64el0 (by
        dsimp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
        simp only [hf, Bool.false_eq_true, ↓reduceIte])
    have h2 := IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts.eod_bind bti
      (Prog.test (fun t => featureAt t.regs .FEAT_I8MM) p1 p2).run
      (Prog.test (fun t => featureAt t.regs .FEAT_I8MM) p1 p2) s' hb' hcfg.aarch64 hcfg.aa64el0 rfl
    exact h1.symm.trans h2
  · simp only [↓reduceIte]
    have h1 := IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts.eod_bind bti
      (Prog.test (fun t => featureAt t.regs .FEAT_I8MM) p1 p2).run p1 s' hb' hcfg.aarch64
      hcfg.aa64el0 (by
        dsimp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
        simp only [hf, ↓reduceIte])
    have h2 := IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts.eod_bind bti
      (Prog.test (fun t => featureAt t.regs .FEAT_I8MM) p1 p2).run
      (Prog.test (fun t => featureAt t.regs .FEAT_I8MM) p1 p2) s' hb' hcfg.aarch64 hcfg.aa64el0 rfl
    exact h1.symm.trans h2

public theorem step_SudotElement : Forms.VectorArithmetic.SudotElement.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SudotElement.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SudotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SudotElement.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SudotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SudotElement.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SudotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SudotElement.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SudotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SudotElement.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SudotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SudotElement.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SudotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SudotElement.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SudotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hvp : Forms.VectorArithmetic.SudotElement.ungatedExec.prog x =
      Std.VectorResult.prog
        [(VectorArithDotKernel.MixedDotProduct.Source.indexed false
          ⟨(x.h +++ x.l).toNat, by omega⟩).site]
        ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorArithDotKernel.MixedDotProduct.value
          (VectorArithDotKernel.MixedDotProduct.Source.indexed false
            ⟨(x.h +++ x.l).toNat, by omega⟩)
          (x.q == 1#1) ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩
          ⟨(x.m +++ x.rm).toNat, by omega⟩) := by
    dsimp only [Forms.VectorArithmetic.SudotElement.ungatedExec,
      Forms.VectorArithmetic.PairSpec.exec, Forms.VectorArithmetic.SudotElement.wide,
      Forms.VectorArithmetic.SudotElement.source, Forms.VectorArithmetic.SudotElement.dst,
      Forms.VectorArithmetic.SudotElement.lhs, Forms.VectorArithmetic.SudotElement.rhs]
    rw [mixedSite_eq]
    exact vectorResult_prog_eq _ _ (fun r => mixedValue_eq _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · dsimp only [Forms.Impl.BtiStep.caseOff, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.SudotElement.exec, Forms.Impl.FeatureProgram.wrap]
    rw [hvp]
    exact (VectorArithDotForms.step_sudot_elt x.q x.l x.m x.rm x.h x.rn x.rd _ pc s false ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hl hm hrm hh hrn hrd).trans
      (eodW_test_run ready false hbti _ _)
  · dsimp only [Forms.Impl.BtiStep.caseOn, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.SudotElement.exec, Forms.Impl.FeatureProgram.wrap]
    rw [hvp]
    exact (VectorArithDotForms.step_sudot_elt x.q x.l x.m x.rm x.h x.rn x.rd _ pc s true ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hl hm hrm hh hrn hrd).trans
      (eodW_test_run ready true hbti _ _)

public theorem step_UsdotElement : Forms.VectorArithmetic.UsdotElement.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsdotElement.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsdotElement.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsdotElement.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsdotElement.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsdotElement.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsdotElement.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsdotElement.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsdotElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hvp : Forms.VectorArithmetic.UsdotElement.ungatedExec.prog x =
      Std.VectorResult.prog
        [(VectorArithDotKernel.MixedDotProduct.Source.indexed true
          ⟨(x.h +++ x.l).toNat, by omega⟩).site]
        ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorArithDotKernel.MixedDotProduct.value
          (VectorArithDotKernel.MixedDotProduct.Source.indexed true
            ⟨(x.h +++ x.l).toNat, by omega⟩)
          (x.q == 1#1) ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩
          ⟨(x.m +++ x.rm).toNat, by omega⟩) := by
    dsimp only [Forms.VectorArithmetic.UsdotElement.ungatedExec,
      Forms.VectorArithmetic.PairSpec.exec, Forms.VectorArithmetic.UsdotElement.wide,
      Forms.VectorArithmetic.UsdotElement.source, Forms.VectorArithmetic.UsdotElement.dst,
      Forms.VectorArithmetic.UsdotElement.lhs, Forms.VectorArithmetic.UsdotElement.rhs]
    rw [mixedSite_eq]
    exact vectorResult_prog_eq _ _ (fun r => mixedValue_eq _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · dsimp only [Forms.Impl.BtiStep.caseOff, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.UsdotElement.exec, Forms.Impl.FeatureProgram.wrap]
    rw [hvp]
    exact (VectorArithDotForms.step_usdot_elt x.q x.l x.m x.rm x.h x.rn x.rd _ pc s false ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hl hm hrm hh hrn hrd).trans
      (eodW_test_run ready false hbti _ _)
  · dsimp only [Forms.Impl.BtiStep.caseOn, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.UsdotElement.exec, Forms.Impl.FeatureProgram.wrap]
    rw [hvp]
    exact (VectorArithDotForms.step_usdot_elt x.q x.l x.m x.rm x.h x.rn x.rd _ pc s true ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hl hm hrm hh hrn hrd).trans
      (eodW_test_run ready true hbti _ _)

public theorem step_UsdotVector : Forms.VectorArithmetic.UsdotVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsdotVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsdotVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsdotVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsdotVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsdotVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hvp : Forms.VectorArithmetic.UsdotVector.ungatedExec.prog x =
      Std.VectorResult.prog [VectorArithDotKernel.MixedDotProduct.Source.uniform.site]
        ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorArithDotKernel.MixedDotProduct.value .uniform
          (x.q == 1#1) ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩
          ⟨x.rm.toNat, x.rm.isLt⟩) := by
    dsimp only [Forms.VectorArithmetic.UsdotVector.ungatedExec,
      Forms.VectorArithmetic.PairSpec.exec, Forms.VectorArithmetic.UsdotVector.wide,
      Forms.VectorArithmetic.UsdotVector.source, Forms.VectorArithmetic.UsdotVector.dst,
      Forms.VectorArithmetic.UsdotVector.lhs, Forms.VectorArithmetic.UsdotVector.rhs]
    rw [mixedSite_eq]
    exact vectorResult_prog_eq _ _ (fun r => mixedValue_eq _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · dsimp only [Forms.Impl.BtiStep.caseOff, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.UsdotVector.exec, Forms.Impl.FeatureProgram.wrap]
    rw [hvp]
    exact (VectorArithDotForms.step_usdot_vec x.q x.rm x.rn x.rd _ pc s false ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd).trans
      (eodW_test_run ready false hbti _ _)
  · dsimp only [Forms.Impl.BtiStep.caseOn, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.UsdotVector.exec, Forms.Impl.FeatureProgram.wrap]
    rw [hvp]
    exact (VectorArithDotForms.step_usdot_vec x.q x.rm x.rn x.rd _ pc s true ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd).trans
      (eodW_test_run ready true hbti _ _)

end IsaWitness.Release.FormsStep.VectorArithDot2
