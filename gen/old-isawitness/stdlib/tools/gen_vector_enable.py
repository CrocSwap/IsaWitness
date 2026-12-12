#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate the structurally identical EL0 SVE and SME enable normalization proofs."""

from argparse import ArgumentParser

from gen_reg_data import HEADER, STD

from module_header import module_source as lean_module_source


def theorem(stream):
    kind = "SME" if stream else "OriginalSVE"
    mode = "true" if stream else "false"
    site = 621 if stream else 620
    en = "SMEN" if stream else "ZEN"
    upper = "ESM" if stream else "EZ"
    leaf = "TSM" if stream else "TZ"
    return f"""
theorem is{kind}Enabled_run (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    Is{kind}Enabled EL0 s =
      .ok (enabledPlan {mode} s.regs).1 (BtiStep.bumpsState (enabledPlan {mode} s.regs).2 s) := by
  let s0 := bumpState {site} s
  let s1 := BtiStep.bumpsState (el0Sites s.regs) s0
  let s2 := BtiStep.bumpsState (hostSites s.regs) s1
  let s3 := BtiStep.bumpsState (el2Sites s.regs) s2
  have hs0 : s0.regs = s.regs := rfl
  have hs1 : s1.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans hs0
  have hs2 : s2.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans hs1
  have hs3 : s3.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans hs2
  have mode : ELUsingAArch32 EL0 s0 = .ok (el0A32 s.regs) s1 :=
    el0Mode_run s0 el0 h32 h64
  have host : IsInHost () s1 = .ok (hostAt s.regs) s2 := by
    rw [isInHost_run s1 (by rwa [hs1]) (by rwa [hs1]) (by rwa [hs1]), hs1]
  have el2 : EL2Enabled () s2 = .ok (el2At s.regs) s3 := by
    rw [el2Query_run s2 (by rwa [hs2]) (by rwa [hs2]), hs2]
  have lvl3 : HaveEL EL3 s3 = .ok (hasEL3 s.regs) s3 := by rw [haveEL_run, hs3, haveEL3_eq _ h32]
  have hs01 : BtiStep.bumpsState ({site} :: el0Sites s.regs) s = s1 := rfl
  have hs012 : BtiStep.bumpsState (({site} :: el0Sites s.regs) ++ hostSites s.regs) s = s2 := by
    simp only [BtiStep.bumpsState, List.foldl_append]
    rfl
  have hs0123 : BtiStep.bumpsState (({site} :: el0Sites s.regs) ++ hostSites s.regs ++ el2Sites s.regs) s = s3 := by
    simp only [BtiStep.bumpsState, List.foldl_append]
    rfl
  simp only [List.cons_append, List.append_assoc] at hs012 hs0123
  have draw0 (l : ChoiceLabel) (t : State) :
      undefined_bool_at l () t = .ok (oracleChoiceSource.chooseAt .bool l t.choiceState) t := rfl
  have hl (t : State) :
      ((liftM (undefined_bool_at (nextLabel {site} s) ()) : SailME Bool Bool) :
        SailM (Except (Sail.Error exception ⊕ Bool) Bool)) t =
      .ok (.ok (oracleChoiceSource.chooseAt .bool (nextLabel {site} s) t.choiceState)) t :=
    lift_ok _ _ _ _ (draw0 _ _)
  have label : ((liftM (PreSail.occLabel {site}) : SailME Bool ChoiceLabel) :
      SailM (Except (Sail.Error exception ⊕ Bool) ChoiceLabel)) s = .ok (.ok (nextLabel {site} s)) s0 :=
    lift_ok _ _ _ _ (occLabel_run _ _)
  have vhe (t : State) : HaveVirtHostExt () t = .ok (featureAt t.regs .FEAT_VHE) t :=
    feature_run .FEAT_VHE t
  unfold Is{kind}Enabled SailME.run PreSail.PreSailME.run
  simp only [bind, EStateM.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, label, hl,
    lift_ok (β := Bool) _ _ _ _ mode, lift_ok (β := Bool) _ _ _ _ host,
    lift_ok (β := Bool) _ _ _ _ el2, lift_ok (β := Bool) _ _ _ _ lvl3, lift_read (β := Bool),
    lift_ok (β := Bool) _ _ _ _ (vhe _), pure, ExceptT.pure, EStateM.pure, el0, hs1, hs2, hs3]
  cases mode0 : el0A32 s.regs
  · cases host0 : hostAt s.regs <;> cases h2 : el2At s.regs <;> cases h3 : hasEL3 s.regs <;>
      rcases bit2_cases (_get_CPACR_EL1_Type_{en} (s.regs.bank_BitVec_64 .CPACR_EL1))
        with b1 | b1 | b1 | b1 <;>
      simp (config := {{decide := true}}) [enabledPlan, mode0, host0, h2, h3, el1Blocked, el2Blocked, el3Blocked, el2TrapUsesFpen,
        el0, hs1, hs2, hs3, b1, hs01, hs012, hs0123, fpenCase, sail_ite_apply, EStateM.pure, EStateM.bind,
        ExceptT.bindCont, lift_read (β := Bool), lift_ok (β := Bool) _ _ _ _ host,
        lift_ok (β := Bool) _ _ _ _ el2, lift_ok (β := Bool) _ _ _ _ lvl3,
        lift_ok (β := Bool) _ _ _ _ (vhe _), SailME.throw, PreSail.PreSailME.throw,
        Sail.BitVec.extractLsb, BitVec.extractLsb, pure] <;> try rfl
    all_goals
      by_cases v : featureAt s.regs .FEAT_VHE = true <;>
      by_cases e2h : _get_HCR_EL2_Type_E2H (s.regs.bank_BitVec_64 .HCR_EL2) = 1#1 <;>
      by_cases e3 : _get_CPTR_EL3_Type_{upper} (s.regs.bank_BitVec_64 .CPTR_EL3) = 0#1 <;>
      by_cases trap : _get_CPTR_EL2_Type_{leaf} (s.regs.bank_BitVec_64 .CPTR_EL2) = 1#1 <;>
        simp (config := {{decide := true}}) [v, e2h, e3, trap, h2, h3, el0, hs1, hs2, hs3, mode0, hs01, hs012, hs0123, fpenCase,
          sail_ite_apply, EStateM.pure, EStateM.bind, ExceptT.bindCont, lift_read (β := Bool),
          lift_ok (β := Bool) _ _ _ _ host, lift_ok (β := Bool) _ _ _ _ el2, lift_ok (β := Bool) _ _ _ _ lvl3,
          lift_ok (β := Bool) _ _ _ _ (vhe _), SailME.throw, PreSail.PreSailME.throw,
          Sail.BitVec.extractLsb, BitVec.extractLsb, pure] <;> try rfl <;> try rfl
    all_goals
      rcases bit2_cases (_get_CPTR_EL2_Type_{en} (s.regs.bank_BitVec_64 .CPTR_EL2))
        with b2 | b2 | b2 | b2 <;>
      by_cases htge : _get_HCR_EL2_Type_TGE (s.regs.bank_BitVec_64 .HCR_EL2) = 1#1 <;>
      simp (config := {{decide := true}}) [b2, htge, v, e2h, e3, trap, Sail.BitVec.extractLsb, BitVec.extractLsb, fpenCase,
        el0, hs1, hs2, hs3, h2, h3, sail_ite_apply, EStateM.pure, EStateM.bind, ExceptT.bindCont,
        lift_read (β := Bool), lift_ok (β := Bool) _ _ _ _ host, lift_ok (β := Bool) _ _ _ _ el2,
        lift_ok (β := Bool) _ _ _ _ lvl3, SailME.throw, PreSail.PreSailME.throw, pure] <;> try rfl

  · simp [enabledPlan, mode0, hs01, EStateM.pure, pure]

"""


COMBINE = """
def activePlan (r : Regs) : Bool × List Nat :=
  if streaming r then enabledPlan true r
  else if featureAt r .FEAT_SVE then enabledPlan false r else (false, [])

theorem askEnabled_run (k : Bool → Prog) (s : State) :
    (askEnabled k).run s = (k (activePlan s.regs).1).run (BtiStep.bumpsState (activePlan s.regs).2 s) := by
  cases a : streaming s.regs <;> cases b : featureAt s.regs .FEAT_SVE <;>
    simp [askEnabled, activePlan, testRegs, a, b, queryMode_run, BtiStep.bumpsState]

theorem vectorEnabled_run (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    IsSVEEnabled s.regs.PSTATE.EL s =
      .ok (activePlan s.regs).1 (BtiStep.bumpsState (activePlan s.regs).2 s) := by
  cases hs : featureAt s.regs .FEAT_SME <;> cases hv : featureAt s.regs .FEAT_SVE <;>
    rcases bit1_cases s.regs.PSTATE.SM with hm | hm <;>
    simp [IsSVEEnabled, HaveSME, HaveSVE, feature_run, streaming, activePlan, hs, hv, hm,
      el0, bind, EStateM.bind, PreSail.readReg_apply, pure_apply, BtiStep.bumpsState,
      isOriginalSVEEnabled_run s el0 h32 h64, isSMEEnabled_run s el0 h32 h64]

#print axioms vectorEnabled_run
"""


def generate():
    generated = theorem(False) + theorem(True)
    return f"""{HEADER}
import IsaWitness.Std.Kit.VectorEnable

/-! Frozen SVE and SME enable-query equations. Generated by `tools/gen_vector_enable.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.VectorEnable
{generated}{COMBINE}
end IsaWitness.Std.VectorEnable
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = STD / "Kit/VectorEnableModel.lean"
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert path.read_text() == source
    else:
        path.write_text(source)


if __name__ == "__main__":
    main()
