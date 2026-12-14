/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Kit.Reads
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.ScalarFP.Table1
import IsaWitness.Forms.ScalarFP.Data3
import IsaWitness.Forms.ScalarFP.Data4
import IsaWitness.Forms.ScalarFP.Data5
import IsaWitness.Forms.ScalarFP.Data6

set_option autoImplicit false
namespace IsaWitness.Forms.Table.ReadsScalarFP
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.Forms.Impl IsaWitness.Forms.Kit.Reads

rd_rule SimdAccess.askFullA64 SimdAccess.askFullA64_reads
rd_rule Forms.ScalarFP.SimdToFixed.programAt Forms.ScalarFP.SimdToFixed.programAt_reads
rd_rule Forms.ScalarFP.Convert.programAt Forms.ScalarFP.Convert.programAt_reads
rd_rule Forms.ScalarFP.SimdFromFixed.programAt Forms.ScalarFP.SimdFromFixed.programAt_reads
rd_rule SimdAccess.checkFpen SimdAccess.checkFpen_reads
rd_rule SimdAccess.checkAdvSimd SimdAccess.checkAdvSimd_reads
rd_rule SimdAccess.testRegs SimdAccess.testRegs_reads
rd_rule EodCases.eodW EodCases.eodW_reads
rd_rule BtiStep.bumps BtiStep.bumps_reads
rd_rule BtiStep.decodePrefix BtiStep.prefix_reads
rd_rule Forms.ScalarFP.Move.program Forms.ScalarFP.Move.program_reads
rd_rule Forms.ScalarFP.Sign.program Forms.ScalarFP.Sign.program_reads
rd_rule Forms.ScalarFP.Compare.program Forms.ScalarFP.Compare.program_reads
rd_rule Forms.ScalarFP.FmovGen.program Forms.ScalarFP.FmovGen.program_reads
rd_rule Forms.ScalarFP.JavaScriptToInt.program Forms.ScalarFP.JavaScriptToInt.program_reads
rd_rule Forms.ScalarFP.ToInt.programWithRounding Forms.ScalarFP.ToInt.programWithRounding_reads
rd_rule Forms.ScalarFP.ToInt.program Forms.ScalarFP.ToInt.program_reads
rd_rule Forms.ScalarFP.SimdToFixed.program Forms.ScalarFP.SimdToFixed.program_reads
rd_rule Forms.ScalarFP.Convert.program Forms.ScalarFP.Convert.program_reads
rd_rule Forms.ScalarFP.MinMax.program Forms.ScalarFP.MinMax.program_reads
rd_rule Forms.ScalarFP.Precision.program Forms.ScalarFP.Precision.program_reads
rd_rule Forms.ScalarFP.ScalarRoundIntegralN.program
  Forms.ScalarFP.ScalarRoundIntegralN.program_reads
rd_rule Forms.ScalarFP.ScalarRoundIntegral.program
  Forms.ScalarFP.ScalarRoundIntegral.program_reads
rd_rule Forms.ScalarFP.SimdNarrowFP.program Forms.ScalarFP.SimdNarrowFP.program_reads
rd_rule Forms.ScalarFP.SimdRoundIntegralN.program
  Forms.ScalarFP.SimdRoundIntegralN.program_reads
rd_rule Forms.ScalarFP.SimdFromFixed.program Forms.ScalarFP.SimdFromFixed.program_reads
rd_rule Forms.ScalarFP.SimdOddNarrow.program Forms.ScalarFP.SimdOddNarrow.program_reads
rd_rule Forms.ScalarFP.SimdRoundIntegral.program
  Forms.ScalarFP.SimdRoundIntegral.program_reads
rd_rule Forms.ScalarFP.SimdWidenFP.program Forms.ScalarFP.SimdWidenFP.program_reads

private theorem sfp_feat : Loc.field RField.FeatureImpl ∈ Forms.ScalarFP.reads := by decide
private theorem sfp_toint_feat : Loc.field RField.FeatureImpl ∈ Forms.ScalarFP.ToInt.reads := by
    decide
private theorem sfp_conv_feat : Loc.field RField.FeatureImpl ∈ Forms.ScalarFP.Convert.reads := by
    decide
private theorem sfp_cmp_feat : Loc.field RField.FeatureImpl ∈ Forms.ScalarFP.Compare.reads := by
    decide

private theorem sfp_btiReads : ∀ l ∈ BtiStep.btiReads, l ∈ Forms.ScalarFP.reads :=
  list_sub_of_all rfl
rd_side sfp_btiReads
rd_side Forms.ScalarFP.Convert.btiReads
rd_side Forms.ScalarFP.ToInt.btiReads
rd_side Forms.ScalarFP.Compare.btiReads
private theorem sfp_access : ∀ l ∈ SimdAccess.accessReads, l ∈ Forms.ScalarFP.reads :=
  list_sub_of_all rfl
private theorem sfp_toint_access : ∀ l ∈ SimdAccess.accessReads, l ∈ Forms.ScalarFP.ToInt.reads :=
  list_sub_of_all rfl
private theorem sfp_conv_access : ∀ l ∈ SimdAccess.accessReads, l ∈ Forms.ScalarFP.Convert.reads :=
  list_sub_of_all rfl
private theorem sfp_cmp_access : ∀ l ∈ SimdAccess.accessReads, l ∈ Forms.ScalarFP.Compare.reads :=
  list_sub_of_all rfl
rd_side sfp_access
rd_side sfp_toint_access
rd_side sfp_conv_access
rd_side sfp_cmp_access
rd_side Forms.ScalarFP.fpcr_agree
private theorem sfp_feat_regs (f : Model.Feature) :
    SimdAccess.ReadsRegs Forms.ScalarFP.reads (fun r => featureAt r f) :=
  fun _ _ h => FeatureGate.feature_agree f h sfp_feat
private theorem sfp_toint_feat_regs (f : Model.Feature) :
    SimdAccess.ReadsRegs Forms.ScalarFP.ToInt.reads (fun r => featureAt r f) :=
  fun _ _ h => FeatureGate.feature_agree f h sfp_toint_feat
private theorem sfp_conv_feat_regs (f : Model.Feature) :
    SimdAccess.ReadsRegs Forms.ScalarFP.Convert.reads (fun r => featureAt r f) :=
  fun _ _ h => FeatureGate.feature_agree f h sfp_conv_feat
private theorem sfp_cmp_feat_regs (f : Model.Feature) :
    SimdAccess.ReadsRegs Forms.ScalarFP.Compare.reads (fun r => featureAt r f) :=
  fun _ _ h => FeatureGate.feature_agree f h sfp_cmp_feat
rd_side sfp_feat_regs
rd_side sfp_toint_feat_regs
rd_side sfp_conv_feat_regs
rd_side sfp_cmp_feat_regs
rd_side sfp_feat
rd_side sfp_toint_feat
rd_side sfp_conv_feat
rd_side sfp_cmp_feat

private theorem sfp_move_bti : ∀ l ∈ BtiStep.btiReads, l ∈ Forms.ScalarFP.Move.reads :=
  list_sub_of_all rfl
private theorem sfp_move_feat : Loc.field RField.FeatureImpl ∈ Forms.ScalarFP.Move.reads := by
    decide
private theorem sfp_move_feat_regs (f : Model.Feature) :
    SimdAccess.ReadsRegs Forms.ScalarFP.Move.reads (fun r => featureAt r f) :=
  fun _ _ h => FeatureGate.feature_agree f h sfp_move_feat

private theorem unscaledProgram_reads {real : Type} [Model.SailReal real] [Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) {w : Nat} (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w)
    (unsigned : Bool) (d n : Fin 32) :
    (Forms.ScalarFP.SimdFromFixed.unscaledProgram (real := real) fmt g unsigned d n).Reads
      Forms.ScalarFP.reads := by
  have result (operand : BitVec w) (fpcr : BitVec 64) (merge : Bool) :
      (Forms.ScalarFP.SimdFromFixed.unscaledResultProg (real := real) fmt g unsigned fpcr operand
        d merge).Reads Forms.ScalarFP.reads := by
    unfold Forms.ScalarFP.SimdFromFixed.unscaledResultProg
    dsimp only
    cases merge
    · exact .bump (Forms.ScalarFP.SimdFromFixed.lane_reads fmt g
        (Forms.ScalarFP.SimdFromFixed.zeroFraction fmt) unsigned d operand fpcr _)
    · exact .peek (Forms.ScalarFP.readV_agree d 128) (fun seed => .bump
        (Forms.ScalarFP.SimdFromFixed.lane_reads fmt g
          (Forms.ScalarFP.SimdFromFixed.zeroFraction fmt) unsigned d operand fpcr seed))
  unfold Forms.ScalarFP.SimdFromFixed.unscaledProgram
  apply SimdAccess.checkAdvSimd_reads Forms.ScalarFP.reads_access
  exact .peek (Forms.ScalarFP.readV_agree n w) fun operand =>
    .peek Forms.ScalarFP.fpcr_agree fun fpcr => by
      unfold Forms.ScalarFP.SimdFromFixed.unscaledMergeProg
      split
      · exact Forms.ScalarFP.merging_reads _ (fun _ _ _ => rfl) _ (result operand fpcr)
      · exact result operand fpcr false

private theorem toInt_programScaled_reads {real : Type} [Model.SailReal real]
    [Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (size : Forms.ScalarFP.Convert.IntSize)
    (d : BitVec 5) (n : Fin 32) (unsigned : Bool) (fraction : Forms.ScalarFP.ToInt.Fraction size) :
    (Forms.ScalarFP.ToInt.programScaled (real := real) fmt size d n unsigned fraction).Reads
      Forms.ScalarFP.ToInt.reads :=
  Forms.ScalarFP.ToInt.programCore_reads fmt size d n unsigned
    Forms.ScalarFP.ToFixed.Rounding.towardZero 4244 4245 (Forms.ScalarFP.ToInt.fracBits fraction)

private theorem sfp_fpsr : Loc.field RField.FPSR ∈ Forms.ScalarFP.reads := by decide
private theorem sfp_len : ∀ l ∈ SimdReg.lengthReads, l ∈ Forms.ScalarFP.reads :=
  list_sub_of_all rfl
private theorem sfp_state : ∀ l ∈ VectorEnable.stateReads, l ∈ Forms.ScalarFP.reads :=
  list_sub_of_all rfl
private theorem sfp_z (d : Fin 32) : Loc.z d ∈ Forms.ScalarFP.reads :=
  of_decide_eq_true (List.all_eq_true.mp (by decide :
    (List.finRange 32).all (fun i => decide (Loc.z i ∈ Forms.ScalarFP.reads)) = true)
    d (List.mem_finRange d))

private theorem negateProg_reads {real : Type} [Model.SailReal real] [Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (neg : Bool) (v : BitVec fmt.bits) (k : BitVec fmt.bits → Prog)
    (hk : ∀ x, (k x).Reads Forms.ScalarFP.reads) :
    (Forms.ScalarFP.NegatedArithmetic.negateProg (real := real) fmt neg v k).Reads
      Forms.ScalarFP.reads := by
  unfold Forms.ScalarFP.NegatedArithmetic.negateProg
  cases neg
  · exact hk v
  · exact .peek Forms.ScalarFP.fpcr_agree fun _ =>
      Forms.ScalarFP.Effects.lower_reads _ _ Forms.ScalarFP.reads_access sfp_fpsr hk

private theorem fusedProgram_reads {real : Type} [Model.SailReal real] [Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (negN negA : Bool) (d n m a : Fin 32) :
    (Forms.ScalarFP.NegatedArithmetic.fusedProgram (real := real) fmt negN negA d n m a).Reads
      Forms.ScalarFP.reads := by
  unfold Forms.ScalarFP.NegatedArithmetic.fusedProgram Forms.ScalarFP.NegatedArithmetic.bodyProg
  apply SimdAccess.checkFpen_reads Forms.ScalarFP.reads_access
  refine .peek (Forms.ScalarFP.fusedOperands_agree fmt a n m) fun args =>
    .peek Forms.ScalarFP.fpcr_agree fun ctrl =>
      Forms.ScalarFP.merging_reads (fun _ => ctrl) (fun _ _ _ => rfl) _ fun merge => ?_
  have core (seed : BitVec 128) :
      (Forms.ScalarFP.NegatedArithmetic.fusedProgCore (real := real) fmt negN negA d args.1
        args.2.1 args.2.2 ctrl seed).Reads Forms.ScalarFP.reads := by
    unfold Forms.ScalarFP.NegatedArithmetic.fusedProgCore
    exact negateProg_reads fmt negA _ _ fun _ => negateProg_reads fmt negN _ _ fun _ =>
      Forms.ScalarFP.Effects.lower_reads _ _ Forms.ScalarFP.reads_access sfp_fpsr fun _ =>
        SimdReg.writeV_reads d _ Forms.ScalarFP.reads_access sfp_len sfp_state (sfp_z d)
          (fun _ _ _ => rfl)
  cases merge
  · exact core 0#128
  · exact .peek (Forms.ScalarFP.readV_agree a 128) core

private theorem mulProgram_reads {real : Type} [Model.SailReal real] [Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (d n m : Fin 32) :
    (Forms.ScalarFP.NegatedArithmetic.mulProgram (real := real) fmt d n m).Reads
      Forms.ScalarFP.reads := by
  unfold Forms.ScalarFP.NegatedArithmetic.mulProgram Forms.ScalarFP.NegatedArithmetic.bodyProg
  apply SimdAccess.checkFpen_reads Forms.ScalarFP.reads_access
  refine .peek (Forms.ScalarFP.binaryOperands_agree fmt n m) fun args =>
    .peek Forms.ScalarFP.fpcr_agree fun ctrl =>
      Forms.ScalarFP.merging_reads (fun _ => ctrl) (fun _ _ _ => rfl) _ fun merge => ?_
  have core (seed : BitVec 128) :
      (Forms.ScalarFP.NegatedArithmetic.mulProgCore (real := real) fmt d args.1 args.2 ctrl
        seed).Reads Forms.ScalarFP.reads := by
    unfold Forms.ScalarFP.NegatedArithmetic.mulProgCore
    exact Forms.ScalarFP.Effects.lower_reads _ _ Forms.ScalarFP.reads_access sfp_fpsr fun _ =>
      negateProg_reads fmt true _ _ fun _ =>
        SimdReg.writeV_reads d _ Forms.ScalarFP.reads_access sfp_len sfp_state (sfp_z d)
          (fun _ _ _ => rfl)
  cases merge
  · exact core 0#128
  · exact .peek (Forms.ScalarFP.readV_agree n 128) core

private theorem vr_bti : ∀ l ∈ BtiStep.btiReads, l ∈ VectorResult.reads := list_sub_of_all rfl
private theorem vr_access : ∀ l ∈ SimdAccess.accessReads, l ∈ VectorResult.reads :=
  list_sub_of_all rfl
private theorem vr_len : ∀ l ∈ SimdReg.lengthReads, l ∈ VectorResult.reads :=
  list_sub_of_all rfl
private theorem vr_state : ∀ l ∈ VectorEnable.stateReads, l ∈ VectorResult.reads :=
  list_sub_of_all rfl
private theorem vr_feat : Loc.field RField.FeatureImpl ∈ VectorResult.reads := by decide
private theorem vr_feat_regs (f : Model.Feature) :
    SimdAccess.ReadsRegs VectorResult.reads (fun r => featureAt r f) :=
  fun _ _ h => FeatureGate.feature_agree f h vr_feat
private theorem vr_z (d : Fin 32) : Loc.z d ∈ VectorResult.reads :=
  of_decide_eq_true (List.all_eq_true.mp (by decide :
    (List.finRange 32).all (fun i => decide (Loc.z i ∈ VectorResult.reads)) = true)
    d (List.mem_finRange d))
private theorem fmov_move_reads (fmt : Forms.ScalarFP.Format) (d n : Fin 32) :
    (Forms.ScalarFP.Fmov.move fmt d n).Reads VectorResult.reads := by
  unfold Forms.ScalarFP.Fmov.move
  apply SimdAccess.checkFpen_reads vr_access
  exact .peek ((fun r r''' h => by simp only [SimdReg.readV, SimdReg.agree_Z h n (vr_z n)])) fun _
      =>
    SimdReg.writeV_reads d _ vr_access vr_len vr_state (vr_z d) (fun _ _ _ => rfl)

rd_side sfp_move_bti
rd_side sfp_move_feat_regs
rd_side vr_bti
rd_side vr_feat_regs
rd_rule Forms.ScalarFP.SimdFromFixed.unscaledProgram unscaledProgram_reads
rd_rule Forms.ScalarFP.ToInt.programScaled toInt_programScaled_reads
rd_rule Forms.ScalarFP.NegatedArithmetic.fusedProgram fusedProgram_reads
rd_rule Forms.ScalarFP.NegatedArithmetic.mulProgram mulProgram_reads
rd_rule Forms.ScalarFP.Fmov.move fmov_move_reads

public section
theorem rs_0 : Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_1 : Forms.ScalarFP.FcvtpuFullScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtpuFullScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_2 : Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_3 : Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_4 : Forms.ScalarFP.FromIntScaled.Ucvtf.data.AllProgs
    (·.Reads Forms.ScalarFP.FromIntScaled.Ucvtf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_5 : Forms.ScalarFP.MinMax.Fmin.data.AllProgs
    (·.Reads Forms.ScalarFP.MinMax.Fmin.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_6 : Forms.ScalarFP.Fcvtnu.data.AllProgs (·.Reads Forms.ScalarFP.Fcvtnu.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_7 : Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_8 : Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_9 : Forms.ScalarFP.FmovGen.data.AllProgs (·.Reads Forms.ScalarFP.FmovGen.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_10 : Forms.ScalarFP.FcvtzuHalfScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtzuHalfScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_11 : Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_12 : Forms.ScalarFP.Fabs.data.AllProgs (·.Reads Forms.ScalarFP.Fabs.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_13 : Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.AllProgs
    (·.Reads Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_14 : Forms.ScalarFP.FcvtmsHalfVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtmsHalfVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_15 : Forms.ScalarFP.FcvtpsFullVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtpsFullVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_16 : Forms.ScalarFP.FcvtpuFullVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtpuFullVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_17 : Forms.ScalarFP.FcvtauFullScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtauFullScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_18 : Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_19 : Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_20 : Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_21 : Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.AllProgs
    (·.Reads Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_22 : Forms.ScalarFP.FcvtnsFullScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtnsFullScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_23 : Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.AllProgs
    (·.Reads Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_24 : Forms.ScalarFP.FcvtnuFullScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtnuFullScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_25 : Forms.ScalarFP.FcvtzuHalfVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtzuHalfVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_26 : Forms.ScalarFP.FcvtnsFullVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtnsFullVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_27 : Forms.ScalarFP.FcvtzsFullScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtzsFullScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_28 : Forms.ScalarFP.FcvtzsHalfScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtzsHalfScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_29 : Forms.ScalarFP.ToIntScaled.Fcvtzs.data.AllProgs
    (·.Reads Forms.ScalarFP.ToIntScaled.Fcvtzs.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_30 : Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_31 : Forms.ScalarFP.Fcvtzu.data.AllProgs (·.Reads Forms.ScalarFP.Fcvtzu.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_32 : Forms.ScalarFP.Fcvtzs.data.AllProgs (·.Reads Forms.ScalarFP.Fcvtzs.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_33 : Forms.ScalarFP.Fjcvtzs.data.AllProgs (·.Reads Forms.ScalarFP.Fjcvtzs.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_34 : Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_35 : Forms.ScalarFP.MinMax.Fminnm.data.AllProgs
    (·.Reads Forms.ScalarFP.MinMax.Fminnm.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_36 : Forms.ScalarFP.FcvtpuHalfVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtpuHalfVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_37 : Forms.ScalarFP.FcvtmsHalfScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtmsHalfScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_38 : Forms.ScalarFP.Fcvtn.data.AllProgs (·.Reads Forms.ScalarFP.Fcvtn.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_39 : Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_40 : Forms.ScalarFP.NegatedArithmetic.Fmsub.data.AllProgs
    (·.Reads Forms.ScalarFP.NegatedArithmetic.Fmsub.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_41 : Forms.ScalarFP.FcvtpsHalfVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtpsHalfVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_42 : Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.AllProgs
    (·.Reads Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_43 : Forms.ScalarFP.Fcsel.data.AllProgs (·.Reads Forms.ScalarFP.Fcsel.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rs_44 : Forms.ScalarFP.FcvtmsFullScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtmsFullScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_45 : Forms.ScalarFP.Fneg.data.AllProgs (·.Reads Forms.ScalarFP.Fneg.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_46 : Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.AllProgs
    (·.Reads Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_47 : Forms.ScalarFP.FcvtzsHalfVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtzsHalfVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_48 : Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_49 : Forms.ScalarFP.FcvtmuHalfVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtmuHalfVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_50 : Forms.ScalarFP.FcvtasHalfVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtasHalfVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_51 : Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.AllProgs
    (·.Reads Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_52 : Forms.ScalarFP.FcvtauFullVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtauFullVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_53 : Forms.ScalarFP.Fcmp.data.AllProgs (·.Reads Forms.ScalarFP.Fcmp.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_54 : Forms.ScalarFP.FcvtmuFullVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtmuFullVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_55 : Forms.ScalarFP.Fcvtau.data.AllProgs (·.Reads Forms.ScalarFP.Fcvtau.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_56 : Forms.ScalarFP.FcvtnsHalfScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtnsHalfScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_57 : Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_58 : Forms.ScalarFP.ToIntScaled.Fcvtzu.data.AllProgs
    (·.Reads Forms.ScalarFP.ToIntScaled.Fcvtzu.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_59 : Forms.ScalarFP.Fcvtms.data.AllProgs (·.Reads Forms.ScalarFP.Fcvtms.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_60 : Forms.ScalarFP.Fcvtas.data.AllProgs (·.Reads Forms.ScalarFP.Fcvtas.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_61 : Forms.ScalarFP.Fccmp.data.AllProgs (·.Reads Forms.ScalarFP.Fccmp.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_62 : Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_63 : Forms.ScalarFP.Fcvtmu.data.AllProgs (·.Reads Forms.ScalarFP.Fcvtmu.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_64 : Forms.ScalarFP.FcvtmuHalfScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtmuHalfScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_65 : Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_66 : Forms.ScalarFP.MinMax.Fmaxnm.data.AllProgs
    (·.Reads Forms.ScalarFP.MinMax.Fmaxnm.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_67 : Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_68 : Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_69 : Forms.ScalarFP.Scvtf.data.AllProgs (·.Reads Forms.ScalarFP.Scvtf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_70 : Forms.ScalarFP.FcvtpuHalfScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtpuHalfScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_71 : Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_72 : Forms.ScalarFP.FcvtasFullVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtasFullVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_73 : Forms.ScalarFP.FcvtpsHalfScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtpsHalfScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_74 : Forms.ScalarFP.Fcvtl.data.AllProgs (·.Reads Forms.ScalarFP.Fcvtl.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_75 : Forms.ScalarFP.FcvtasHalfScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtasHalfScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_76 : Forms.ScalarFP.FcvtxnScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtxnScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_77 : Forms.ScalarFP.Fcvtps.data.AllProgs (·.Reads Forms.ScalarFP.Fcvtps.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_78 : Forms.ScalarFP.FcvtnsHalfVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtnsHalfVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_79 : Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.AllProgs
    (·.Reads Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_80 : Forms.ScalarFP.FcvtxnVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtxnVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_81 : Forms.ScalarFP.Fcvtns.data.AllProgs (·.Reads Forms.ScalarFP.Fcvtns.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_82 : Forms.ScalarFP.FromIntScaled.Scvtf.data.AllProgs
    (·.Reads Forms.ScalarFP.FromIntScaled.Scvtf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_83 : Forms.ScalarFP.Fcvtpu.data.AllProgs (·.Reads Forms.ScalarFP.Fcvtpu.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_84 : Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_85 : Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.AllProgs
    (·.Reads Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_86 : Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_87 : Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_88 : Forms.ScalarFP.Fcvt.data.AllProgs (·.Reads Forms.ScalarFP.Fcvt.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_89 : Forms.ScalarFP.FcvtauHalfScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtauHalfScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_90 : Forms.ScalarFP.FcvtzuFullVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtzuFullVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_91 : Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_92 : Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs
    (·.Reads Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_93 : Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs
    (·.Reads Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_94 : Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_95 : Forms.ScalarFP.Fccmpe.data.AllProgs (·.Reads Forms.ScalarFP.Fccmpe.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_96 : Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_97 : Forms.ScalarFP.Ucvtf.data.AllProgs (·.Reads Forms.ScalarFP.Ucvtf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_98 : Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs
    (·.Reads Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_99 : Forms.ScalarFP.MinMax.Fmax.data.AllProgs
    (·.Reads Forms.ScalarFP.MinMax.Fmax.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_100 : Forms.ScalarFP.FcvtauHalfVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtauHalfVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_101 : Forms.ScalarFP.FcvtzsFullVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtzsFullVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_102 : Forms.ScalarFP.Fcmpe.data.AllProgs (·.Reads Forms.ScalarFP.Fcmpe.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_103 : Forms.ScalarFP.FcvtmsFullVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtmsFullVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_104 : Forms.ScalarFP.FmovImm.data.AllProgs (·.Reads Forms.ScalarFP.FmovImm.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rs_105 : Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_106 : Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_107 : Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_108 : Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_109 : Forms.ScalarFP.FcvtnuHalfVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtnuHalfVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_110 : Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_111 : Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.AllProgs
    (·.Reads Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_112 : Forms.ScalarFP.FcvtzuFullScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtzuFullScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_113 : Forms.ScalarFP.FcvtasFullScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtasFullScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_114 : Forms.ScalarFP.FcvtnuFullVector.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtnuFullVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_115 : Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtpsFullScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_116 : Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtnuHalfScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_117 : Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs
    (·.Reads Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_118 : Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_119 : Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.FcvtmuFullScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_120 : Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_121 : Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_122 : Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs
    (·.Reads Forms.ScalarFP.NegatedArithmetic.Fnmul.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rs_123 : Forms.ScalarFP.Fmov.data.AllProgs (·.Reads Forms.ScalarFP.Fmov.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rs_124 : Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.AllProgs
    (·.Reads Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
end
end IsaWitness.Forms.Table.ReadsScalarFP
