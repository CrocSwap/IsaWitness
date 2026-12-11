/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SveAccess.Program
public import IsaWitness.Std.Kit.VectorEnable
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.VectorEnable
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.AlwaysErr
public import IsaWitness.Std.Kit.SveAccess.Modes.Common
import all IsaWitness.Std.Kit.SveAccess.Modes.Common

@[expose] public section
namespace IsaWitness.Std.SveAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess Regime
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option pp.maxSteps 9000
set_option linter.unusedSimpArgs false

open IsaWitness.Std.SveAccess.Internal

theorem Internal.originalAccess_run_c15 (next : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (sve : featureAt s.regs .FEAT_SVE = true)
    (h3 : ¬hasEL3 s.regs = true) (ez3 : ¬_get_CPTR_EL3_Type_EZ (s.regs.bank_BitVec_64 .CPTR_EL3) = 0#1)
    (tfp3 : ¬_get_CPTR_EL3_Type_TFP (s.regs.bank_BitVec_64 .CPTR_EL3) = 1#1) (h : ¬hostAt s.regs = true) :
    (CheckOriginalSVEEnabled () >>= fun _ => next.run) s =
      (checkVectorMode false next).run s := by
  let beforeHost := bumpState 1710 s
  let beforeEL2 := BtiStep.bumpsState (hostSites s.regs) beforeHost
  let beforeEL3 := BtiStep.bumpsState (el2Sites s.regs) beforeEL2
  have hHost : beforeHost.regs = s.regs := rfl
  have hEL2 : beforeEL2.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans hHost
  have hEL3 : beforeEL3.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans hEL2
  have foldBeforeEL3 : BtiStep.bumpsState (el2Sites s.regs) beforeEL2 = beforeEL3 := rfl
  have cHost : ReadyBtiStep.ExecutionConfig beforeHost.regs := hHost.symm ▸ cfg
  have cEL2 : ReadyBtiStep.ExecutionConfig beforeEL2.regs := hEL2.symm ▸ cfg
  have cEL3 : ReadyBtiStep.ExecutionConfig beforeEL3.regs := hEL3.symm ▸ cfg
  have host := isInHost_run beforeHost cHost.el0 cHost.noAArch32Above cHost.aa64el0
  have el2 := el2Query_run beforeEL2 cEL2.noAArch32Above cEL2.aa64el0
  have host' : IsInHost () (bumpState 1710 s) = .ok (hostAt s.regs) beforeEL2 := by
    simpa only [hHost, beforeHost, beforeEL2] using host
  have el2' : EL2Enabled () beforeEL2 = .ok (el2At s.regs) beforeEL3 := by
    simpa only [hEL2, beforeEL3] using el2
  have inputMode : s.regs.PSTATE.EL = 0#2 := cfg.el0
  have beforeEL2Mode : beforeEL2.regs.PSTATE.EL = 0#2 := cEL2.el0
  have beforeEL3Mode : beforeEL3.regs.PSTATE.EL = 0#2 := cEL3.el0
  have has3 : HaveEL EL3 beforeEL3 = .ok (hasEL3 s.regs) beforeEL3 := by
    rw [haveEL_run, hEL3, haveEL3_eq _ cfg.noAArch32Above]
  have hVhe : HaveVirtHostExt () beforeEL3 = .ok (featureAt s.regs .FEAT_VHE) beforeEL3 := by
    simp [HaveVirtHostExt, feature_run, hEL3]
  have has2_of_active : el2At s.regs = true → hasEL2 s.regs = true := by
    intro h
    have parts : hasEL2 s.regs = true ∧ (!hasEL3 s.regs || nonSecure s.regs ||
        (secureEL2 s.regs && secureEL2Allowed s.regs)) = true := by
      simpa only [el2At, Bool.and_eq_true] using h
    exact parts.1
  have fpenMode : (if featureAt s.regs .FEAT_VHE = true then
      (.ok (_get_HCR_EL2_Type_E2H (s.regs.bank_BitVec_64 .HCR_EL2) == 1#1) beforeEL3 : EStateM.Result
        (Sail.Error exception) State Bool)
      else .ok false beforeEL3) = .ok (el2TrapUsesFpen s.regs) beforeEL3 := by
    cases hv : featureAt s.regs .FEAT_VHE <;> simp [hv, el2TrapUsesFpen]
  have trap1 := sveTrap_run EL1 beforeEL2 cEL2 rfl (by decide)
  have trap2 (existsEL2 : hasEL2 s.regs = true) :
      SVEAccessTrap EL2 beforeEL3 = (sveTrap EL2).run beforeEL3 := by
    apply sveTrap_run _ _ cEL3 _ (by decide)
    rw [hEL3, haveEL2_eq s.regs cfg.noAArch32Above, existsEL2]
  have trap3 (existsEL3 : hasEL3 s.regs = true) :
      SVEAccessTrap EL3 beforeEL3 = (sveTrap EL3).run beforeEL3 := by
    apply sveTrap_run _ _ cEL3 _ (by decide)
    rw [hEL3, haveEL3_eq s.regs cfg.noAArch32Above, existsEL3]
  simp only [checkVectorMode, Prog.run_bump, askHost_run, hHost]
  change _ = (if hostAt s.regs then checkVectorEL2 false next
    else testRegs (VectorEnable.el1Blocked false) (vectorTrap false EL1)
      (testRegs el1FpenDisabled (fpTrap EL1) (checkVectorEL2 false next))).run beforeEL2
  unfold CheckOriginalSVEEnabled
  simp [HaveSVE, feature_run, sve, ArmFull.assert, PreSail.assert, bind, EStateM.bind, pure_apply,
    haveEL_run, haveEL3_eq _ cfg.noAArch32Above, PreSail.readReg_apply, el3Priority_run,
    occLabel_run, PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
    cfg.el0, cHost.el0, cEL2.el0, cEL3.el0, beforeHost, host, hHost, hEL2, hEL3,
    sail_ite_apply, result_ite, fpenCase]
  simp [h3, ez3, tfp3, host', el2', cfg.el0, hEL2, hEL3, beforeEL2Mode, beforeEL3Mode,
    PreSail.readReg_apply, pure_apply, result_ite]
  all_goals
    simp [h, checkVectorEL2, askEL2_run, hEL2, el2', beforeEL2Mode,
      PreSail.readReg_apply, pure_apply, result_ite]

  all_goals
    simp [bump_regs, cfg.el0, beforeEL2Mode, beforeEL3Mode, hEL2, hEL3, el2', haveEL_run,
      haveEL3_eq _ cfg.noAArch32Above, pure_apply, PreSail.readReg_apply, Prog.run_test,
      testRegs, result_ite, fpenCase, VectorEnable.el1Blocked, el1FpenDisabled]
  all_goals
    obtain ⟨_, _, tookSVE1⟩ := (ae_sveAccessTrap EL1).err beforeEL2
    obtain ⟨_, _, tookFP1⟩ := (ae_fpTrap EL1).err beforeEL2
    simp only [EL1] at tookSVE1 tookFP1 trap1
    rcases bit2_cases (_get_CPACR_EL1_Type_ZEN (s.regs.bank_BitVec_64 .CPACR_EL1)) with hz | hz | hz | hz <;>
      rcases bit2_cases (_get_CPACR_EL1_Type_FPEN (s.regs.bank_BitVec_64 .CPACR_EL1)) with hf | hf | hf | hf <;>
      simp (config := {failIfUnchanged := false, decide := true}) [hz, hf, tookSVE1, tookFP1, ← trap1, vectorTrap, fpTrap_result, EL0, EL1,
        inputMode, el2', hEL2, hEL3, beforeEL2Mode, beforeEL3Mode, bind, EStateM.bind, result_ite,
        PreSail.readReg_apply, pure_apply, testRegs, sail_ite_apply, Sail.BitVec.extractLsb]

  all_goals
    by_cases active : el2At s.regs = true <;>
      by_cases hostMode : el2TrapUsesFpen s.regs = true <;>
      simp (config := {failIfUnchanged := false, decide := true}) [active, hostMode, hVhe, fpenMode,
        beforeEL3Mode, inputMode, hEL3, has3, haveEL_run, haveEL3_eq _ cfg.noAArch32Above, EL0,
        HaveVirtHostExt, feature_run, testRegs, Prog.run_test, VectorEnable.el2Blocked,
        checkVectorEL3, vectorTrap, checkEL3, VectorEnable.el3Blocked, el3TrapEnabled,
        fpTrap_result, el3TrapUndefined_run, h3, ez3, tfp3, sailThrow, PreSail.sailThrow,
        EStateM.throw, pure_apply, PreSail.readReg_apply, bind, EStateM.bind]

  all_goals
    obtain ⟨_, _, tookSVE2⟩ := (ae_sveAccessTrap EL2).err beforeEL3
    obtain ⟨_, _, tookFP2⟩ := (ae_fpTrap EL2).err beforeEL3
    obtain ⟨_, _, tookSVE3⟩ := (ae_sveAccessTrap EL3).err beforeEL3
    obtain ⟨_, _, tookFP3⟩ := (ae_fpTrap EL3).err beforeEL3
    have matchTrap2 := fun h => trap2 (has2_of_active h)
    simp (config := {failIfUnchanged := false, decide := true}) [inputMode, fpenMode, active, hostMode,
      h3, ez3, tfp3, hEL3, beforeEL3Mode, has3, tookSVE2, tookFP2, tookSVE3, tookFP3,
      ← matchTrap2, ← trap3, fpTrap_result, el3TrapUndefined_run, testRegs, el2TrapUsesFpen, pure_apply,
      sailThrow, PreSail.sailThrow, EStateM.throw, PreSail.readReg_apply, bind, EStateM.bind, result_ite,
      fpenCase, Sail.BitVec.extractLsb, el2TrapTfp, el2TrapFpenDisabled]

  all_goals
    simp (config := {failIfUnchanged := false}) [el2ModeValue, beforeEL3Mode, hEL3, inputMode,
      Sail.BitVec.extractLsb, bit2_cases, fpenCase, result_ite, pure_apply, PreSail.readReg_apply,
      testRegs, Prog.run_test]

  all_goals
    simp (config := {failIfUnchanged := false}) [foldBeforeEL3, BtiStep.bumpsState_regs, hEL2, hEL3,
      h3, ez3, tfp3, el3TrapUndefined_run, inputMode, beforeEL3Mode, active,
      tookSVE2, tookFP2, tookSVE3, tookFP3, ← matchTrap2, ← trap3, fpTrap_result, result_ite]

  all_goals
    have hostBits :
        (el2TrapUsesFpen s.regs = true) ↔
          featureAt s.regs .FEAT_VHE = true ∧
            _get_HCR_EL2_Type_E2H (s.regs.bank_BitVec_64 .HCR_EL2) = 1#1 := by
      simp [el2TrapUsesFpen]
    simp only [hostBits] at hostMode
    simp (config := {failIfUnchanged := false}) [hostMode, foldBeforeEL3, hEL3,
      h3, ez3, tfp3, el3TrapUndefined_run, inputMode, beforeEL3Mode, active]
  all_goals
    first
    | (have hmode : featureAt s.regs .FEAT_VHE = true ∧
            _get_HCR_EL2_Type_E2H (s.regs.bank_BitVec_64 .HCR_EL2) = 1#1 := hostMode
       rcases bit2_cases (_get_CPTR_EL2_Type_ZEN (s.regs.bank_BitVec_64 .CPTR_EL2))
         with hz2 | hz2 | hz2 | hz2 <;>
         rcases bit2_cases (_get_CPTR_EL2_Type_FPEN (s.regs.bank_BitVec_64 .CPTR_EL2))
           with hf2 | hf2 | hf2 | hf2 <;>
         simp (config := {failIfUnchanged := false, decide := true}) [hz2, hf2, hmode, inputMode, askEL2_run, active, hEL2,
           foldBeforeEL3, BtiStep.bumpsState_regs, Prog.run_test, beforeEL3Mode, hEL3, h3, ez3, tfp3, has3, tookSVE2, tookFP2, tookSVE3, tookFP3,
           el3TrapUndefined_run, PreSail.readReg_apply, pure_apply, bind, EStateM.bind, result_ite])
    | (by_cases tz2 : _get_CPTR_EL2_Type_TZ (s.regs.bank_BitVec_64 .CPTR_EL2) = 1#1 <;>
       by_cases tfp2 : _get_CPTR_EL2_Type_TFP (s.regs.bank_BitVec_64 .CPTR_EL2) = 1#1 <;>
       simp (config := {failIfUnchanged := false}) [tz2, tfp2, hostMode, inputMode, askEL2_run, active, hEL2, foldBeforeEL3,
         BtiStep.bumpsState_regs, Prog.run_test, beforeEL3Mode,
         hEL3, h3, ez3, tfp3, has3, tookSVE2, tookFP2, tookSVE3, tookFP3,
         el3TrapUndefined_run, PreSail.readReg_apply, pure_apply, bind, EStateM.bind, result_ite])

  all_goals
    have fp2 := (fpTrap_result EL2 beforeEL3).trans tookFP2
    have fp3 := (fpTrap_result EL3 beforeEL3).trans tookFP3
    first
    | exact fp2.symm
    | exact ((matchTrap2 active).symm.trans tookSVE2).symm
    | skip
  all_goals
    have present3 : haveEL beforeEL3.regs EL3 = hasEL3 s.regs := by
      rw [hEL3, haveEL3_eq _ cfg.noAArch32Above]
    by_cases tge : _get_HCR_EL2_Type_TGE (s.regs.bank_BitVec_64 .HCR_EL2) = 1#1 <;>
      simp (config := {failIfUnchanged := false}) [tge, result_ite, present3, h3, hEL3,
        haveEL3_eq _ cfg.noAArch32Above, ez3, tfp3, tookSVE2, tookFP2, tookSVE3, tookFP3, fp2, fp3]
  all_goals
    first
    | exact ((matchTrap2 active).symm.trans tookSVE2).symm
    | skip
  all_goals
    first
    | (have sve3 := (trap3 h3).symm.trans tookSVE3
       simp (config := {failIfUnchanged := false}) [sve3, result_ite, tookSVE3, tookFP3])
    | skip
    simp (config := {failIfUnchanged := false}) [h3, hEL3, haveEL3_eq _ cfg.noAArch32Above,
      ez3, tfp3, el3TrapUndefined_run, Prog.run_raise, result_ite, tookSVE3, tookFP3, fp3]

  all_goals
    by_cases undef3 : el3TrapUndefined s.regs = true <;>
      simp (config := {failIfUnchanged := false}) [undef3, hEL3, h3, ez3, tfp3, present3,
        tookSVE3, tookFP3, fp3, result_ite]


end IsaWitness.Std.SveAccess
end
