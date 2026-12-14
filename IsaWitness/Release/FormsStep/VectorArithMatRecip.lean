/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithWave3Kit

/-! # Release.FormsStep.VectorArithMatRecip:
    `FormData.Step` for `Smmla`, `Ummla`, `Usmmla`, `Urecpe`, `Ursqrte` (D1100) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithMatRecip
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

private theorem realBti_split {F : Type} {spec : Forms.Impl.RealBtiStep.ExecSpec F}
    {see : Int} {occs : List Nat} {c : Case F} {r : IsaWitness.ModelIface.Model.Regs}
    (hc : c ∈ Forms.Impl.RealBtiStep.cases spec see occs) (hctx : c.ctx.Holds r) :
    (c = Forms.Impl.RealBtiStep.caseOff spec see occs ∧ featureAt r .FEAT_BTI = false) ∨
    (c = Forms.Impl.RealBtiStep.caseOn spec see occs ∧ featureAt r .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · left; exact ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · right; exact ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
    · cases hc

private theorem mmValue_eq (unsA unsB : Bool) (d m n : Fin 32)
    (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.MatrixMultiplyAccumulate.value unsA unsB d m n r =
      VectorArithDotKernel.MatrixMultiplyAccumulate.value unsA unsB d m n r := by
  cases unsA <;> cases unsB <;> rfl

private theorem sqrtWalk_eq (a : Int) : ∀ (fuel : Nat) (b : Int),
    Forms.VectorArithmetic.IntegerReciprocalEstimate.sqrtWalk a fuel b =
      VectorArithDotKernel.IntegerReciprocalEstimate.sqrtWalk a fuel b
  | 0, _ => rfl
  | fuel + 1, b => by
    unfold Forms.VectorArithmetic.IntegerReciprocalEstimate.sqrtWalk
      VectorArithDotKernel.IntegerReciprocalEstimate.sqrtWalk
    rw [sqrtWalk_eq a fuel (b + 1)]; rfl

private theorem sqrtEstimate_eq (a : Int) :
    Forms.VectorArithmetic.IntegerReciprocalEstimate.sqrtEstimate a =
      VectorArithDotKernel.IntegerReciprocalEstimate.sqrtEstimate a := by
  unfold Forms.VectorArithmetic.IntegerReciprocalEstimate.sqrtEstimate
    VectorArithDotKernel.IntegerReciprocalEstimate.sqrtEstimate
  have harg : Forms.VectorArithmetic.IntegerReciprocalEstimate.sqrtArgument a =
      VectorArithDotKernel.IntegerReciprocalEstimate.sqrtArgument a := rfl
  rw [harg, sqrtWalk_eq]

private theorem laneValue_eq (sqrt : Bool) (x : BitVec 32) :
    Forms.VectorArithmetic.IntegerReciprocalEstimate.laneValue sqrt x =
      VectorArithDotKernel.IntegerReciprocalEstimate.laneValue sqrt x := by
  unfold Forms.VectorArithmetic.IntegerReciprocalEstimate.laneValue
    VectorArithDotKernel.IntegerReciprocalEstimate.laneValue
  cases sqrt
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · have hsh : Forms.VectorArithmetic.IntegerReciprocalEstimate.shortInput true x =
        VectorArithDotKernel.IntegerReciprocalEstimate.shortInput true x := rfl
    have harg : Forms.VectorArithmetic.IntegerReciprocalEstimate.estimateArg x =
        VectorArithDotKernel.IntegerReciprocalEstimate.estimateArg x := rfl
    rw [hsh]
    cases VectorArithDotKernel.IntegerReciprocalEstimate.shortInput true x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [harg, sqrtEstimate_eq]
    · simp only [↓reduceIte]

private theorem laneProg_eq {w : Nat} (sqrt : Bool) (op : BitVec w) :
    Forms.VectorArithmetic.IntegerReciprocalVector.laneProg sqrt op =
      VectorArithDotKernel.IntegerReciprocalVector.laneProg sqrt op := by
  funext i acc k
  dsimp only [Forms.VectorArithmetic.IntegerReciprocalVector.laneProg,
    VectorArithDotKernel.IntegerReciprocalVector.laneProg]
  rw [laneValue_eq]
  cases sqrt <;> rfl

private theorem loopProg_eq (sqrt : Bool) (wide : Bool) (d : Fin 32)
    (op seed : BitVec (Forms.VectorLogical.dataSize wide)) :
    Forms.VectorArithmetic.IntegerReciprocalVector.loopProg sqrt wide d op seed =
      VectorArithDotKernel.IntegerReciprocalVector.loopProg sqrt wide d op seed := by
  unfold Forms.VectorArithmetic.IntegerReciprocalVector.loopProg
    VectorArithDotKernel.IntegerReciprocalVector.loopProg
  rw [laneProg_eq]; cases wide <;> rfl

private theorem recipProg_eq (sqrt : Bool) (wide : Bool) (d n : Fin 32) :
    Forms.VectorArithmetic.IntegerReciprocalVector.program sqrt wide d n =
      VectorArithDotKernel.IntegerReciprocalVector.program sqrt wide d n := by
  unfold Forms.VectorArithmetic.IntegerReciprocalVector.program
    VectorArithDotKernel.IntegerReciprocalVector.program
  have hsite : Forms.VectorArithmetic.IntegerReciprocalVector.seedSite sqrt =
      VectorArithDotKernel.IntegerReciprocalVector.seedSite sqrt := by cases sqrt <;> rfl
  have hfirst : Forms.VectorArithmetic.IntegerReciprocalVector.firstLaneSite sqrt =
      VectorArithDotKernel.IntegerReciprocalVector.firstLaneSite sqrt := by cases sqrt <;> rfl
  rw [hsite, hfirst]
  cases wide <;> (
    apply congrArg (Forms.Impl.SimdAccess.checkAdvSimd)
    apply congrArg (Prog.peek _)
    funext op
    apply congrArg (Prog.choose _ _)
    funext seed
    apply congrArg (Prog.bump _)
    exact loopProg_eq sqrt _ d op seed)

public theorem step_Smmla : Forms.VectorArithmetic.Smmla.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Smmla.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Smmla.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Smmla.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Smmla.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Smmla.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Smmla.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.Smmla.exec.prog x =
      Std.VectorResult.prog VectorArithDotKernel.MatrixMultiplyAccumulate.sites
        ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorArithDotKernel.MatrixMultiplyAccumulate.value false false
          ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩) := by
    dsimp only [Forms.VectorArithmetic.Smmla.exec, Forms.VectorArithmetic.PairSpec.exec,
      Forms.VectorArithmetic.Smmla.dst, Forms.VectorArithmetic.Smmla.rhs,
      Forms.VectorArithmetic.Smmla.lhs]
    exact vectorResult_prog_eq _ _ (fun r => mmValue_eq false false _ _ _ r)
  rcases eod_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.Smmla.body, Forms.VectorArithmetic.Smmla.decodeDraws]
    rw [hp]
    have h := VectorArithMatRecipForms.step_smmla x.rm x.rn x.rd _ pc s false ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
    simpa only [VectorArithMatRecipForms.mmProg, Std.SimdAccess.testRegs, Std.BtiStep.bumps,
      List.foldr, Std.EodCases.eodW, Std.EodCases.bteCall,
      Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall] using h
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.Smmla.body, Forms.VectorArithmetic.Smmla.decodeDraws]
    rw [hp]
    have h := VectorArithMatRecipForms.step_smmla x.rm x.rn x.rd _ pc s true ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
    simpa only [VectorArithMatRecipForms.mmProg, Std.SimdAccess.testRegs, Std.BtiStep.bumps,
      List.foldr, Std.EodCases.eodW, Std.EodCases.bteCall,
      Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall] using h

public theorem step_Ummla : Forms.VectorArithmetic.Ummla.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ummla.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ummla.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ummla.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ummla.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ummla.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ummla.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.Ummla.exec.prog x =
      Std.VectorResult.prog VectorArithDotKernel.MatrixMultiplyAccumulate.sites
        ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorArithDotKernel.MatrixMultiplyAccumulate.value true true
          ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩) := by
    dsimp only [Forms.VectorArithmetic.Ummla.exec, Forms.VectorArithmetic.PairSpec.exec,
      Forms.VectorArithmetic.Ummla.dst, Forms.VectorArithmetic.Ummla.rhs,
      Forms.VectorArithmetic.Ummla.lhs]
    exact vectorResult_prog_eq _ _ (fun r => mmValue_eq true true _ _ _ r)
  rcases eod_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.Ummla.body, Forms.VectorArithmetic.Ummla.decodeDraws]
    rw [hp]
    have h := VectorArithMatRecipForms.step_ummla x.rm x.rn x.rd _ pc s false ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
    simpa only [VectorArithMatRecipForms.mmProg, Std.SimdAccess.testRegs, Std.BtiStep.bumps,
      List.foldr, Std.EodCases.eodW, Std.EodCases.bteCall,
      Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall] using h
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.Ummla.body, Forms.VectorArithmetic.Ummla.decodeDraws]
    rw [hp]
    have h := VectorArithMatRecipForms.step_ummla x.rm x.rn x.rd _ pc s true ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
    simpa only [VectorArithMatRecipForms.mmProg, Std.SimdAccess.testRegs, Std.BtiStep.bumps,
      List.foldr, Std.EodCases.eodW, Std.EodCases.bteCall,
      Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall] using h

public theorem step_Usmmla : Forms.VectorArithmetic.Usmmla.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Usmmla.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Usmmla.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Usmmla.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Usmmla.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Usmmla.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Usmmla.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.Usmmla.exec.prog x =
      Std.VectorResult.prog VectorArithDotKernel.MatrixMultiplyAccumulate.sites
        ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorArithDotKernel.MatrixMultiplyAccumulate.value true false
          ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩) := by
    dsimp only [Forms.VectorArithmetic.Usmmla.exec, Forms.VectorArithmetic.PairSpec.exec,
      Forms.VectorArithmetic.Usmmla.dst, Forms.VectorArithmetic.Usmmla.rhs,
      Forms.VectorArithmetic.Usmmla.lhs]
    exact vectorResult_prog_eq _ _ (fun r => mmValue_eq true false _ _ _ r)
  rcases eod_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.Usmmla.body, Forms.VectorArithmetic.Usmmla.decodeDraws]
    rw [hp]
    have h := VectorArithMatRecipForms.step_usmmla x.rm x.rn x.rd _ pc s false ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
    simpa only [VectorArithMatRecipForms.mmProg, Std.SimdAccess.testRegs, Std.BtiStep.bumps,
      List.foldr, Std.EodCases.eodW, Std.EodCases.bteCall,
      Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall] using h
  · dsimp only [Forms.Impl.EodCases.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.VectorArithmetic.Usmmla.body, Forms.VectorArithmetic.Usmmla.decodeDraws]
    rw [hp]
    have h := VectorArithMatRecipForms.step_usmmla x.rm x.rn x.rd _ pc s true ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
    simpa only [VectorArithMatRecipForms.mmProg, Std.SimdAccess.testRegs, Std.BtiStep.bumps,
      List.foldr, Std.EodCases.eodW, Std.EodCases.bteCall,
      Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall] using h

public theorem step_Urecpe : Forms.VectorArithmetic.Urecpe.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Urecpe.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Urecpe.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsz : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Urecpe.encode x) 22 1 = x.sz := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Urecpe.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Urecpe.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Urecpe.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Urecpe.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Urecpe.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : (Forms.VectorArithmetic.Urecpe.exec.forCarrier real).prog x =
      VectorArithMatRecipForms.recipProg false x.sz x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    dsimp only [Forms.Impl.RealBtiStep.ExecSpec.forCarrier, Forms.VectorArithmetic.Urecpe.exec,
      Forms.VectorArithmetic.Urecpe.wide,
      Forms.VectorArithmetic.Urecpe.dst, Forms.VectorArithmetic.Urecpe.src,
      VectorArithMatRecipForms.recipProg]
    rw [recipProg_eq]
  rcases realBti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · dsimp only [Forms.Impl.RealBtiStep.caseOff]
    rw [caseOff_eq hp]
    exact VectorArithMatRecipForms.step_urecpe x.q x.sz x.rn x.rd _ pc s false ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrn hrd
  · dsimp only [Forms.Impl.RealBtiStep.caseOn]
    rw [caseOn_eq hp]
    exact VectorArithMatRecipForms.step_urecpe x.q x.sz x.rn x.rd _ pc s true ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrn hrd

public theorem step_Ursqrte : Forms.VectorArithmetic.Ursqrte.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ursqrte.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ursqrte.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsz : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ursqrte.encode x) 22 1 = x.sz := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ursqrte.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ursqrte.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ursqrte.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ursqrte.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ursqrte.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : (Forms.VectorArithmetic.Ursqrte.exec.forCarrier real).prog x =
      VectorArithMatRecipForms.recipProg true x.sz x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    dsimp only [Forms.Impl.RealBtiStep.ExecSpec.forCarrier, Forms.VectorArithmetic.Ursqrte.exec,
      Forms.VectorArithmetic.Ursqrte.wide,
      Forms.VectorArithmetic.Ursqrte.dst, Forms.VectorArithmetic.Ursqrte.src,
      VectorArithMatRecipForms.recipProg]
    rw [recipProg_eq]
  rcases realBti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · dsimp only [Forms.Impl.RealBtiStep.caseOff]
    rw [caseOff_eq hp]
    exact VectorArithMatRecipForms.step_ursqrte x.q x.sz x.rn x.rd _ pc s false ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrn hrd
  · dsimp only [Forms.Impl.RealBtiStep.caseOn]
    rw [caseOn_eq hp]
    exact VectorArithMatRecipForms.step_ursqrte x.q x.sz x.rn x.rd _ pc s true ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsz hrn hrd

end IsaWitness.Release.FormsStep.VectorArithMatRecip
