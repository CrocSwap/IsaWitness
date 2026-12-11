/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.CntdBinding
public import IsaWitness.Std.Kit.EodCases
public import IsaWitness.Std.Kit.SveAccess.Reads
public import IsaWitness.Std.Forms.Sve.CountResult
public import IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Kit.GprResult
public import IsaWitness.Std.Forms.Sve.Cntd.Defs
import all IsaWitness.Std.Forms.Sve.Cntd.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Cntd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SveAccess SveCount
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000

private theorem allBti : ∀ l ∈ BtiStep.btiReads, l ∈ reads := by
  intro l h; simp [reads, h]

private theorem allAccess : ∀ l ∈ accessReads, l ∈ reads := by
  intro l h; simp [reads, h]

private theorem allLength : ∀ l ∈ SimdReg.lengthReads, l ∈ reads := by
  intro l h; simp [reads, h]

private theorem finish_reads (x : Fields) : (finish x.imm4 x.pattern x.rd).Reads reads := by
  have destination : (GprResult.prog [1743] x.rd (countValue x.imm4 x.pattern)).Reads reads := by
    unfold GprResult.prog
    apply BtiStep.bumps_reads
    apply Prog.Reads.setRegs
    · intro s t r r' _ agrees
      apply GprResult.write_agree
      have len := SimdReg.lengthAt_reads allAccess allLength r r' agrees
      simp only [countValue, len]
      rfl
    · exact .done
  unfold finish
  exact testRegs_reads (by simd_reads allAccess) (SimdReg.lengthSetup_reads allAccess true destination)
    (SimdReg.lengthSetup_reads allAccess false destination)

theorem body_reads (bti : Bool) (x : Fields) : (body bti x).Reads reads := by
  unfold body testRegs
  apply Prog.Reads.test
  · intro s t agrees
    have feature := agree_features agrees (allAccess _ (by decide))
    simp only [available, featureAt_congr feature]
  · exact EodCases.eodW_reads allBti _ (checkSVE_reads allAccess (finish_reads x))
  · exact EodCases.eodW_reads allBti _ (.raise (by intros; rfl))

noncomputable def spec : FormSpec form :=
  EodCases.spec body [] reads body_reads encode encode_mask encode_inj (fun word mask _ => encode_onto word mask)
    (by decide) rfl

theorem decode_eq_of_exec (execEq :
    ∀ x : Fields, ∀ s : State, ReadyBtiStep.ExecutionConfig s.regs → available s.regs = true →
      execBody x s = (checkSVE (finish x.imm4 x.pattern x.rd)).run s) :
    EodCases.DecodeEq form encode body [] := by
  intro bti real _ x pc s ready btiOn
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  change decode_CNTD_R_S__ 3#2 x.imm4 x.pattern x.rd t = (body bti x).run t
  have config : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩
  have readyBti : featureAt t.regs .FEAT_BTI = bti := btiOn
  cases hs : featureAt t.regs .FEAT_SVE <;> cases hm : featureAt t.regs .FEAT_SME
  · simp only [decode_CNTD_R_S__, HaveSVE, HaveSME, feature_run, hs, hm, Bool.not_false,
      Bool.false_or, Bool.false_eq_true, ite_false, ite_true, bind, EStateM.bind, Regime.pure_apply,
      body, testRegs, Prog.run_test, available]
    exact EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) undef t readyBti config.aarch64 config.aa64el0 rfl
  all_goals
    have featureOn : available t.regs = true := by simp [available, hs, hm]
    have lifted := EodCases.eod_bind bti (execBody x) (checkSVE (finish x.imm4 x.pattern x.rd))
      t readyBti config.aarch64 config.aa64el0 (execEq x t config featureOn)
    unfold execBody at lifted
    simpa only [decode_CNTD_R_S__, HaveSVE, HaveSME, feature_run, hs, hm, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, bind, EStateM.bind, Regime.pure_apply, body, testRegs,
      Prog.run_test, featureOn] using lifted

end IsaWitness.Std.Forms.Sve.Cntd
end
