/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C1Unalloc
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MrsReadSelection
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MrsReadSelection
public import IsaWitness.ModelIface.Step.Shims

/-!
# C1: the 64 feature-ID encodings at the dispatcher

For each encoding (CRm = 0..7, op2 = 0..7) of op0 = 3, op1 = 0, CRn = 0: the dispatcher's selected
    handler
(42 allocated handlers, 22 unallocated encodings), each computed by `rfl`, and the EL0 trap of the
    dispatched
read. Generated from the dispatcher table (`MrsDispatch.selectedHandler`).
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode.MrsDispatch

@[expose] public section

namespace IsaWitness.Std.ArchFacts.C1
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-! ## The allocated handlers trap -/

/-- What an allocated handler does at EL0 with FEAT_IDST. -/
private def HandlerTraps
    (H : BitVec 2 → BitVec 2 → BitVec 3 → BitVec 4 → BitVec 3 → BitVec 4 → Int → SailM Unit) :
    Prop :=
  ∀ (s u : State) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (e2 : Bool),
    Same s u → s.regs.PSTATE.EL = 0#2 → featureAt s.regs .FEAT_IDST = true →
    RQ s (EL2Enabled ()) e2 →
    Regime.haveEL s.regs (el0TrapTarget e2 (Register.HCR_EL2.get s.regs)) = true →
    Lead (H 0#2 3#2 0#3 0#4 op2 crm t) u (fun next => ∃ record,
      record.exceptype = .Exception_SystemRegisterTrap ∧
      record.syndrome = issOf (Register.«__ThisInstr».get s.regs) ∧
      next = AArch64_TakeException (el0TrapTarget e2 (Register.HCR_EL2.get s.regs)) record
          s.regs._PC 0)


set_option hygiene false in
local macro "hsimp" : tactic => `(tactic| (try simp (config := { decide := true }) only [ite_true, ite_false,
  Bool.false_eq_true, pure_bind, bind_assoc, Bool.true_and, Bool.false_and, Bool.and_true,
      Bool.and_false,
  Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, hel, hidst, hT, EL0, EL1, EL2, EL3, bne,
  Bool.not_true, Bool.not_false, Exception.pstate_get, beq_self_eq_true]))

set_option hygiene false in
local macro "hstep" : tactic => `(tactic| first
  | (refine lr (by assumption) (rq_readReg s _) fun _ _ => ?_)
  | (refine lr (by assumption) (rq_feature s _) fun _ _ => ?_)
  | (refine lr (by assumption) hE2 fun _ _ => ?_)
  | (refine lr (by assumption) (rq_pure s _) fun _ _ => ?_)
  | (refine trap_at s _ (by assumption) _ _ _ (by first | rfl | decide) hel ?_ hhave;
       unfold el0TrapTarget; simp only [hT]; decide))

set_option hygiene false in
local macro "handler_tac" : tactic => `(tactic| (
  intro s u op2 crm t e2 hsu hel hidst hE2 hhave
  obtain ⟨tge, hT⟩ : ∃ tge, _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = tge := ⟨_, rfl⟩
  rcases (by decide : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1) tge with rfl | rfl <;> cases e2 <;>
    repeat (hsimp; hstep)))

private theorem traps_ID_AA64AFR0_EL1_SysRegRead_d690252709f00b61 : HandlerTraps
    ID_AA64AFR0_EL1_SysRegRead_d690252709f00b61 :=
  by
  unfold HandlerTraps ID_AA64AFR0_EL1_SysRegRead_d690252709f00b61
  handler_tac

private theorem traps_ID_AA64AFR1_EL1_SysRegRead_1072eb4f153853b5 : HandlerTraps
    ID_AA64AFR1_EL1_SysRegRead_1072eb4f153853b5 :=
  by
  unfold HandlerTraps ID_AA64AFR1_EL1_SysRegRead_1072eb4f153853b5
  handler_tac

private theorem traps_ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417 : HandlerTraps
    ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417 :=
  by
  unfold HandlerTraps ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417
  handler_tac

private theorem traps_ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4 : HandlerTraps
    ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4 :=
  by
  unfold HandlerTraps ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4
  handler_tac

private theorem traps_ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5 : HandlerTraps
    ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5 :=
  by
  unfold HandlerTraps ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5
  handler_tac

private theorem traps_ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9 : HandlerTraps
    ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9 :=
  by
  unfold HandlerTraps ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9
  handler_tac

private theorem traps_ID_AA64ISAR2_EL1_SysRegRead_c585336ab0c39b5d : HandlerTraps
    ID_AA64ISAR2_EL1_SysRegRead_c585336ab0c39b5d :=
  by
  unfold HandlerTraps ID_AA64ISAR2_EL1_SysRegRead_c585336ab0c39b5d
  handler_tac

private theorem traps_ID_AA64MMFR0_EL1_SysRegRead_52d0be9703325603 : HandlerTraps
    ID_AA64MMFR0_EL1_SysRegRead_52d0be9703325603 :=
  by
  unfold HandlerTraps ID_AA64MMFR0_EL1_SysRegRead_52d0be9703325603
  handler_tac

private theorem traps_ID_AA64MMFR1_EL1_SysRegRead_8e0c46321a1a5a47 : HandlerTraps
    ID_AA64MMFR1_EL1_SysRegRead_8e0c46321a1a5a47 :=
  by
  unfold HandlerTraps ID_AA64MMFR1_EL1_SysRegRead_8e0c46321a1a5a47
  handler_tac

private theorem traps_ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21 : HandlerTraps
    ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21 :=
  by
  unfold HandlerTraps ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21
  handler_tac

private theorem traps_ID_AA64MMFR3_EL1_SysRegRead_a84482354ffb3943 : HandlerTraps
    ID_AA64MMFR3_EL1_SysRegRead_a84482354ffb3943 :=
  by
  unfold HandlerTraps ID_AA64MMFR3_EL1_SysRegRead_a84482354ffb3943
  handler_tac

private theorem traps_ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b : HandlerTraps
    ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b :=
  by
  unfold HandlerTraps ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b
  handler_tac

private theorem traps_ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe : HandlerTraps
    ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe :=
  by
  unfold HandlerTraps ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe
  handler_tac

private theorem traps_ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23 : HandlerTraps
    ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23 :=
  by
  unfold HandlerTraps ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23
  handler_tac

private theorem traps_ID_AA64PFR2_EL1_SysRegRead_c98524f93c119d97 : HandlerTraps
    ID_AA64PFR2_EL1_SysRegRead_c98524f93c119d97 :=
  by
  unfold HandlerTraps ID_AA64PFR2_EL1_SysRegRead_c98524f93c119d97
  handler_tac

private theorem traps_ID_AA64SMFR0_EL1_SysRegRead_8f4054d57f9da064 : HandlerTraps
    ID_AA64SMFR0_EL1_SysRegRead_8f4054d57f9da064 :=
  by
  unfold HandlerTraps ID_AA64SMFR0_EL1_SysRegRead_8f4054d57f9da064
  handler_tac

private theorem traps_ID_AA64ZFR0_EL1_SysRegRead_dd573310e3efc3be : HandlerTraps
    ID_AA64ZFR0_EL1_SysRegRead_dd573310e3efc3be :=
  by
  unfold HandlerTraps ID_AA64ZFR0_EL1_SysRegRead_dd573310e3efc3be
  handler_tac

private theorem traps_ID_AFR0_EL1_SysRegRead_8cb989b34cb8a122 : HandlerTraps
    ID_AFR0_EL1_SysRegRead_8cb989b34cb8a122 :=
  by
  unfold HandlerTraps ID_AFR0_EL1_SysRegRead_8cb989b34cb8a122
  handler_tac

private theorem traps_ID_DFR0_EL1_SysRegRead_fd3ff6eac0bbb4f5 : HandlerTraps
    ID_DFR0_EL1_SysRegRead_fd3ff6eac0bbb4f5 :=
  by
  unfold HandlerTraps ID_DFR0_EL1_SysRegRead_fd3ff6eac0bbb4f5
  handler_tac

private theorem traps_ID_DFR1_EL1_SysRegRead_de4a2c9fc10617db : HandlerTraps
    ID_DFR1_EL1_SysRegRead_de4a2c9fc10617db :=
  by
  unfold HandlerTraps ID_DFR1_EL1_SysRegRead_de4a2c9fc10617db
  handler_tac

private theorem traps_ID_ISAR0_EL1_SysRegRead_24c5894e067c2865 : HandlerTraps
    ID_ISAR0_EL1_SysRegRead_24c5894e067c2865 :=
  by
  unfold HandlerTraps ID_ISAR0_EL1_SysRegRead_24c5894e067c2865
  handler_tac

private theorem traps_ID_ISAR1_EL1_SysRegRead_659998c6404a0adc : HandlerTraps
    ID_ISAR1_EL1_SysRegRead_659998c6404a0adc :=
  by
  unfold HandlerTraps ID_ISAR1_EL1_SysRegRead_659998c6404a0adc
  handler_tac

private theorem traps_ID_ISAR2_EL1_SysRegRead_b7383eed8683183b : HandlerTraps
    ID_ISAR2_EL1_SysRegRead_b7383eed8683183b :=
  by
  unfold HandlerTraps ID_ISAR2_EL1_SysRegRead_b7383eed8683183b
  handler_tac

private theorem traps_ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e : HandlerTraps
    ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e :=
  by
  unfold HandlerTraps ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e
  handler_tac

private theorem traps_ID_ISAR4_EL1_SysRegRead_b41d0fd5cce0f813 : HandlerTraps
    ID_ISAR4_EL1_SysRegRead_b41d0fd5cce0f813 :=
  by
  unfold HandlerTraps ID_ISAR4_EL1_SysRegRead_b41d0fd5cce0f813
  handler_tac

private theorem traps_ID_ISAR5_EL1_SysRegRead_7b34ff950445f0bc : HandlerTraps
    ID_ISAR5_EL1_SysRegRead_7b34ff950445f0bc :=
  by
  unfold HandlerTraps ID_ISAR5_EL1_SysRegRead_7b34ff950445f0bc
  handler_tac

private theorem traps_ID_ISAR6_EL1_SysRegRead_c5d967e39ea7cb96 : HandlerTraps
    ID_ISAR6_EL1_SysRegRead_c5d967e39ea7cb96 :=
  by
  unfold HandlerTraps ID_ISAR6_EL1_SysRegRead_c5d967e39ea7cb96
  handler_tac

private theorem traps_ID_MMFR0_EL1_SysRegRead_911dfac1545c3c44 : HandlerTraps
    ID_MMFR0_EL1_SysRegRead_911dfac1545c3c44 :=
  by
  unfold HandlerTraps ID_MMFR0_EL1_SysRegRead_911dfac1545c3c44
  handler_tac

private theorem traps_ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb : HandlerTraps
    ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb :=
  by
  unfold HandlerTraps ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb
  handler_tac

private theorem traps_ID_MMFR2_EL1_SysRegRead_8d15523f6def058f : HandlerTraps
    ID_MMFR2_EL1_SysRegRead_8d15523f6def058f :=
  by
  unfold HandlerTraps ID_MMFR2_EL1_SysRegRead_8d15523f6def058f
  handler_tac

private theorem traps_ID_MMFR3_EL1_SysRegRead_a9cd04d27834c148 : HandlerTraps
    ID_MMFR3_EL1_SysRegRead_a9cd04d27834c148 :=
  by
  unfold HandlerTraps ID_MMFR3_EL1_SysRegRead_a9cd04d27834c148
  handler_tac

private theorem traps_ID_MMFR4_EL1_SysRegRead_f8caea53c1015428 : HandlerTraps
    ID_MMFR4_EL1_SysRegRead_f8caea53c1015428 :=
  by
  unfold HandlerTraps ID_MMFR4_EL1_SysRegRead_f8caea53c1015428
  handler_tac

private theorem traps_ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6 : HandlerTraps
    ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6 :=
  by
  unfold HandlerTraps ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6
  handler_tac

private theorem traps_ID_PFR0_EL1_SysRegRead_51a48b3c62008265 : HandlerTraps
    ID_PFR0_EL1_SysRegRead_51a48b3c62008265 :=
  by
  unfold HandlerTraps ID_PFR0_EL1_SysRegRead_51a48b3c62008265
  handler_tac

private theorem traps_ID_PFR1_EL1_SysRegRead_0333fe2887e1adfd : HandlerTraps
    ID_PFR1_EL1_SysRegRead_0333fe2887e1adfd :=
  by
  unfold HandlerTraps ID_PFR1_EL1_SysRegRead_0333fe2887e1adfd
  handler_tac

private theorem traps_ID_PFR2_EL1_SysRegRead_d9584bfc0ea04005 : HandlerTraps
    ID_PFR2_EL1_SysRegRead_d9584bfc0ea04005 :=
  by
  unfold HandlerTraps ID_PFR2_EL1_SysRegRead_d9584bfc0ea04005
  handler_tac

private theorem traps_MIDR_EL1_SysRegRead_5aac357d91bc3b98 : HandlerTraps
    MIDR_EL1_SysRegRead_5aac357d91bc3b98 :=
  by
  unfold HandlerTraps MIDR_EL1_SysRegRead_5aac357d91bc3b98
  handler_tac

private theorem traps_MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3 : HandlerTraps
    MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3 :=
  by
  unfold HandlerTraps MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3
  handler_tac

private theorem traps_MVFR1_EL1_SysRegRead_ac66b9abd61faeb2 : HandlerTraps
    MVFR1_EL1_SysRegRead_ac66b9abd61faeb2 :=
  by
  unfold HandlerTraps MVFR1_EL1_SysRegRead_ac66b9abd61faeb2
  handler_tac

private theorem traps_MVFR2_EL1_SysRegRead_56cfaa06768c8d8a : HandlerTraps
    MVFR2_EL1_SysRegRead_56cfaa06768c8d8a :=
  by
  unfold HandlerTraps MVFR2_EL1_SysRegRead_56cfaa06768c8d8a
  handler_tac

private theorem traps_REVIDR_EL1_SysRegRead_ec0a78562653e4de : HandlerTraps
    REVIDR_EL1_SysRegRead_ec0a78562653e4de :=
  by
  unfold HandlerTraps REVIDR_EL1_SysRegRead_ec0a78562653e4de
  handler_tac

private theorem traps_VMPIDR_EL2_SysRegRead_6d0c680fdfd4837e : HandlerTraps
    VMPIDR_EL2_SysRegRead_6d0c680fdfd4837e :=
  by
  unfold HandlerTraps VMPIDR_EL2_SysRegRead_6d0c680fdfd4837e
  handler_tac

/-! ## The dispatcher table at the feature-ID encodings -/

private theorem sel_0_0 : selectedHandler 3#2 0#3 0#4 0#3 0#4 = some
    MIDR_EL1_SysRegRead_5aac357d91bc3b98 :=
  by rfl
private theorem sel_0_1 : selectedHandler 3#2 0#3 0#4 1#3 0#4 = none := by rfl
private theorem sel_0_2 : selectedHandler 3#2 0#3 0#4 2#3 0#4 = none := by rfl
private theorem sel_0_3 : selectedHandler 3#2 0#3 0#4 3#3 0#4 = none := by rfl
private theorem sel_0_4 : selectedHandler 3#2 0#3 0#4 4#3 0#4 = none := by rfl
private theorem sel_0_5 : selectedHandler 3#2 0#3 0#4 5#3 0#4 = some
    VMPIDR_EL2_SysRegRead_6d0c680fdfd4837e :=
  by rfl
private theorem sel_0_6 : selectedHandler 3#2 0#3 0#4 6#3 0#4 = some
    REVIDR_EL1_SysRegRead_ec0a78562653e4de :=
  by rfl
private theorem sel_0_7 : selectedHandler 3#2 0#3 0#4 7#3 0#4 = none := by rfl
private theorem sel_1_0 : selectedHandler 3#2 0#3 0#4 0#3 1#4 = some
    ID_PFR0_EL1_SysRegRead_51a48b3c62008265 :=
  by rfl
private theorem sel_1_1 : selectedHandler 3#2 0#3 0#4 1#3 1#4 = some
    ID_PFR1_EL1_SysRegRead_0333fe2887e1adfd :=
  by rfl
private theorem sel_1_2 : selectedHandler 3#2 0#3 0#4 2#3 1#4 = some
    ID_DFR0_EL1_SysRegRead_fd3ff6eac0bbb4f5 :=
  by rfl
private theorem sel_1_3 : selectedHandler 3#2 0#3 0#4 3#3 1#4 = some
    ID_AFR0_EL1_SysRegRead_8cb989b34cb8a122 :=
  by rfl
private theorem sel_1_4 : selectedHandler 3#2 0#3 0#4 4#3 1#4 = some
    ID_MMFR0_EL1_SysRegRead_911dfac1545c3c44 :=
  by rfl
private theorem sel_1_5 : selectedHandler 3#2 0#3 0#4 5#3 1#4 = some
    ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb :=
  by rfl
private theorem sel_1_6 : selectedHandler 3#2 0#3 0#4 6#3 1#4 = some
    ID_MMFR2_EL1_SysRegRead_8d15523f6def058f :=
  by rfl
private theorem sel_1_7 : selectedHandler 3#2 0#3 0#4 7#3 1#4 = some
    ID_MMFR3_EL1_SysRegRead_a9cd04d27834c148 :=
  by rfl
private theorem sel_2_0 : selectedHandler 3#2 0#3 0#4 0#3 2#4 = some
    ID_ISAR0_EL1_SysRegRead_24c5894e067c2865 :=
  by rfl
private theorem sel_2_1 : selectedHandler 3#2 0#3 0#4 1#3 2#4 = some
    ID_ISAR1_EL1_SysRegRead_659998c6404a0adc :=
  by rfl
private theorem sel_2_2 : selectedHandler 3#2 0#3 0#4 2#3 2#4 = some
    ID_ISAR2_EL1_SysRegRead_b7383eed8683183b :=
  by rfl
private theorem sel_2_3 : selectedHandler 3#2 0#3 0#4 3#3 2#4 = some
    ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e :=
  by rfl
private theorem sel_2_4 : selectedHandler 3#2 0#3 0#4 4#3 2#4 = some
    ID_ISAR4_EL1_SysRegRead_b41d0fd5cce0f813 :=
  by rfl
private theorem sel_2_5 : selectedHandler 3#2 0#3 0#4 5#3 2#4 = some
    ID_ISAR5_EL1_SysRegRead_7b34ff950445f0bc :=
  by rfl
private theorem sel_2_6 : selectedHandler 3#2 0#3 0#4 6#3 2#4 = some
    ID_MMFR4_EL1_SysRegRead_f8caea53c1015428 :=
  by rfl
private theorem sel_2_7 : selectedHandler 3#2 0#3 0#4 7#3 2#4 = some
    ID_ISAR6_EL1_SysRegRead_c5d967e39ea7cb96 :=
  by rfl
private theorem sel_3_0 : selectedHandler 3#2 0#3 0#4 0#3 3#4 = some
    MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3 :=
  by rfl
private theorem sel_3_1 : selectedHandler 3#2 0#3 0#4 1#3 3#4 = some
    MVFR1_EL1_SysRegRead_ac66b9abd61faeb2 :=
  by rfl
private theorem sel_3_2 : selectedHandler 3#2 0#3 0#4 2#3 3#4 = some
    MVFR2_EL1_SysRegRead_56cfaa06768c8d8a :=
  by rfl
private theorem sel_3_3 : selectedHandler 3#2 0#3 0#4 3#3 3#4 = none := by rfl
private theorem sel_3_4 : selectedHandler 3#2 0#3 0#4 4#3 3#4 = some
    ID_PFR2_EL1_SysRegRead_d9584bfc0ea04005 :=
  by rfl
private theorem sel_3_5 : selectedHandler 3#2 0#3 0#4 5#3 3#4 = some
    ID_DFR1_EL1_SysRegRead_de4a2c9fc10617db :=
  by rfl
private theorem sel_3_6 : selectedHandler 3#2 0#3 0#4 6#3 3#4 = some
    ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6 :=
  by rfl
private theorem sel_3_7 : selectedHandler 3#2 0#3 0#4 7#3 3#4 = none := by rfl
private theorem sel_4_0 : selectedHandler 3#2 0#3 0#4 0#3 4#4 = some
    ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe :=
  by rfl
private theorem sel_4_1 : selectedHandler 3#2 0#3 0#4 1#3 4#4 = some
    ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23 :=
  by rfl
private theorem sel_4_2 : selectedHandler 3#2 0#3 0#4 2#3 4#4 = some
    ID_AA64PFR2_EL1_SysRegRead_c98524f93c119d97 :=
  by rfl
private theorem sel_4_3 : selectedHandler 3#2 0#3 0#4 3#3 4#4 = none := by rfl
private theorem sel_4_4 : selectedHandler 3#2 0#3 0#4 4#3 4#4 = some
    ID_AA64ZFR0_EL1_SysRegRead_dd573310e3efc3be :=
  by rfl
private theorem sel_4_5 : selectedHandler 3#2 0#3 0#4 5#3 4#4 = some
    ID_AA64SMFR0_EL1_SysRegRead_8f4054d57f9da064 :=
  by rfl
private theorem sel_4_6 : selectedHandler 3#2 0#3 0#4 6#3 4#4 = none := by rfl
private theorem sel_4_7 : selectedHandler 3#2 0#3 0#4 7#3 4#4 = none := by rfl
private theorem sel_5_0 : selectedHandler 3#2 0#3 0#4 0#3 5#4 = some
    ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417 :=
  by rfl
private theorem sel_5_1 : selectedHandler 3#2 0#3 0#4 1#3 5#4 = some
    ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4 :=
  by rfl
private theorem sel_5_2 : selectedHandler 3#2 0#3 0#4 2#3 5#4 = none := by rfl
private theorem sel_5_3 : selectedHandler 3#2 0#3 0#4 3#3 5#4 = none := by rfl
private theorem sel_5_4 : selectedHandler 3#2 0#3 0#4 4#3 5#4 = some
    ID_AA64AFR0_EL1_SysRegRead_d690252709f00b61 :=
  by rfl
private theorem sel_5_5 : selectedHandler 3#2 0#3 0#4 5#3 5#4 = some
    ID_AA64AFR1_EL1_SysRegRead_1072eb4f153853b5 :=
  by rfl
private theorem sel_5_6 : selectedHandler 3#2 0#3 0#4 6#3 5#4 = none := by rfl
private theorem sel_5_7 : selectedHandler 3#2 0#3 0#4 7#3 5#4 = none := by rfl
private theorem sel_6_0 : selectedHandler 3#2 0#3 0#4 0#3 6#4 = some
    ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5 :=
  by rfl
private theorem sel_6_1 : selectedHandler 3#2 0#3 0#4 1#3 6#4 = some
    ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9 :=
  by rfl
private theorem sel_6_2 : selectedHandler 3#2 0#3 0#4 2#3 6#4 = some
    ID_AA64ISAR2_EL1_SysRegRead_c585336ab0c39b5d :=
  by rfl
private theorem sel_6_3 : selectedHandler 3#2 0#3 0#4 3#3 6#4 = none := by rfl
private theorem sel_6_4 : selectedHandler 3#2 0#3 0#4 4#3 6#4 = none := by rfl
private theorem sel_6_5 : selectedHandler 3#2 0#3 0#4 5#3 6#4 = none := by rfl
private theorem sel_6_6 : selectedHandler 3#2 0#3 0#4 6#3 6#4 = none := by rfl
private theorem sel_6_7 : selectedHandler 3#2 0#3 0#4 7#3 6#4 = none := by rfl
private theorem sel_7_0 : selectedHandler 3#2 0#3 0#4 0#3 7#4 = some
    ID_AA64MMFR0_EL1_SysRegRead_52d0be9703325603 :=
  by rfl
private theorem sel_7_1 : selectedHandler 3#2 0#3 0#4 1#3 7#4 = some
    ID_AA64MMFR1_EL1_SysRegRead_8e0c46321a1a5a47 :=
  by rfl
private theorem sel_7_2 : selectedHandler 3#2 0#3 0#4 2#3 7#4 = some
    ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21 :=
  by rfl
private theorem sel_7_3 : selectedHandler 3#2 0#3 0#4 3#3 7#4 = some
    ID_AA64MMFR3_EL1_SysRegRead_a84482354ffb3943 :=
  by rfl
private theorem sel_7_4 : selectedHandler 3#2 0#3 0#4 4#3 7#4 = some
    ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b :=
  by rfl
private theorem sel_7_5 : selectedHandler 3#2 0#3 0#4 5#3 7#4 = none := by rfl
private theorem sel_7_6 : selectedHandler 3#2 0#3 0#4 6#3 7#4 = none := by rfl
private theorem sel_7_7 : selectedHandler 3#2 0#3 0#4 7#3 7#4 = none := by rfl

/-- The dispatched EL0 read of every feature-ID encoding traps to `el0TrapTarget` with ISS `issOf
    ThisInstr`. -/
theorem autoGen_lead (s u : State) (op2 : BitVec 3) (crm : BitVec 4) (hcrm : crm.toNat < 8)
    (t : Int) (e2 : Bool)
    (hsu : Same s u) (hel : s.regs.PSTATE.EL = 0#2) (hidst : featureAt s.regs .FEAT_IDST = true)
    (haa : featureAt s.regs .FEAT_AA32EL2 = false) (hE2 : RQ s (EL2Enabled ()) e2)
    (hhave : Regime.haveEL s.regs (el0TrapTarget e2 (Register.HCR_EL2.get s.regs)) = true) :
    Lead (AArch64_AutoGen_SysRegRead 0#2 3#2 0#3 0#4 op2 crm t) u (fun next => ∃ record,
      record.exceptype = .Exception_SystemRegisterTrap ∧
      record.syndrome = issOf (Register.«__ThisInstr».get s.regs) ∧
      next = AArch64_TakeException (el0TrapTarget e2 (Register.HCR_EL2.get s.regs)) record
          s.regs._PC 0) := by
  rw [dispatch_eq]
  have h3 : ∀ x : BitVec 3, x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x
      = 7#3 :=
    by
    decide
  have h4 : ∀ x : BitVec 4, x.toNat < 8 →
      x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 := by
    decide
  rcases h4 crm hcrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h3 op2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [sel_0_0]; simp only [Option.elim]; exact traps_MIDR_EL1_SysRegRead_5aac357d91bc3b98 s u 0#3
      0#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_0_1]; simp only [Option.elim]; exact unalloc_lead s u 1#3 0#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_0_2]; simp only [Option.elim]; exact unalloc_lead s u 2#3 0#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_0_3]; simp only [Option.elim]; exact unalloc_lead s u 3#3 0#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_0_4]; simp only [Option.elim]; exact unalloc_lead s u 4#3 0#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_0_5]; simp only [Option.elim]; exact traps_VMPIDR_EL2_SysRegRead_6d0c680fdfd4837e s u
      5#3 0#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_0_6]; simp only [Option.elim]; exact traps_REVIDR_EL1_SysRegRead_ec0a78562653e4de s u
      6#3 0#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_0_7]; simp only [Option.elim]; exact unalloc_lead s u 7#3 0#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_1_0]; simp only [Option.elim]; exact traps_ID_PFR0_EL1_SysRegRead_51a48b3c62008265 s u
      0#3 1#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_1_1]; simp only [Option.elim]; exact traps_ID_PFR1_EL1_SysRegRead_0333fe2887e1adfd s u
      1#3 1#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_1_2]; simp only [Option.elim]; exact traps_ID_DFR0_EL1_SysRegRead_fd3ff6eac0bbb4f5 s u
      2#3 1#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_1_3]; simp only [Option.elim]; exact traps_ID_AFR0_EL1_SysRegRead_8cb989b34cb8a122 s u
      3#3 1#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_1_4]; simp only [Option.elim]; exact traps_ID_MMFR0_EL1_SysRegRead_911dfac1545c3c44 s u
      4#3 1#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_1_5]; simp only [Option.elim]; exact traps_ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb s u
      5#3 1#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_1_6]; simp only [Option.elim]; exact traps_ID_MMFR2_EL1_SysRegRead_8d15523f6def058f s u
      6#3 1#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_1_7]; simp only [Option.elim]; exact traps_ID_MMFR3_EL1_SysRegRead_a9cd04d27834c148 s u
      7#3 1#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_2_0]; simp only [Option.elim]; exact traps_ID_ISAR0_EL1_SysRegRead_24c5894e067c2865 s u
      0#3 2#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_2_1]; simp only [Option.elim]; exact traps_ID_ISAR1_EL1_SysRegRead_659998c6404a0adc s u
      1#3 2#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_2_2]; simp only [Option.elim]; exact traps_ID_ISAR2_EL1_SysRegRead_b7383eed8683183b s u
      2#3 2#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_2_3]; simp only [Option.elim]; exact traps_ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e s u
      3#3 2#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_2_4]; simp only [Option.elim]; exact traps_ID_ISAR4_EL1_SysRegRead_b41d0fd5cce0f813 s u
      4#3 2#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_2_5]; simp only [Option.elim]; exact traps_ID_ISAR5_EL1_SysRegRead_7b34ff950445f0bc s u
      5#3 2#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_2_6]; simp only [Option.elim]; exact traps_ID_MMFR4_EL1_SysRegRead_f8caea53c1015428 s u
      6#3 2#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_2_7]; simp only [Option.elim]; exact traps_ID_ISAR6_EL1_SysRegRead_c5d967e39ea7cb96 s u
      7#3 2#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_3_0]; simp only [Option.elim]; exact traps_MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3 s u 0#3
      3#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_3_1]; simp only [Option.elim]; exact traps_MVFR1_EL1_SysRegRead_ac66b9abd61faeb2 s u 1#3
      3#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_3_2]; simp only [Option.elim]; exact traps_MVFR2_EL1_SysRegRead_56cfaa06768c8d8a s u 2#3
      3#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_3_3]; simp only [Option.elim]; exact unalloc_lead s u 3#3 3#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_3_4]; simp only [Option.elim]; exact traps_ID_PFR2_EL1_SysRegRead_d9584bfc0ea04005 s u
      4#3 3#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_3_5]; simp only [Option.elim]; exact traps_ID_DFR1_EL1_SysRegRead_de4a2c9fc10617db s u
      5#3 3#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_3_6]; simp only [Option.elim]; exact traps_ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6 s u
      6#3 3#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_3_7]; simp only [Option.elim]; exact unalloc_lead s u 7#3 3#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_4_0]; simp only [Option.elim]; exact traps_ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe s
      u 0#3 4#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_4_1]; simp only [Option.elim]; exact traps_ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23 s
      u 1#3 4#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_4_2]; simp only [Option.elim]; exact traps_ID_AA64PFR2_EL1_SysRegRead_c98524f93c119d97 s
      u 2#3 4#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_4_3]; simp only [Option.elim]; exact unalloc_lead s u 3#3 4#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_4_4]; simp only [Option.elim]; exact traps_ID_AA64ZFR0_EL1_SysRegRead_dd573310e3efc3be s
      u 4#3 4#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_4_5]; simp only [Option.elim]; exact traps_ID_AA64SMFR0_EL1_SysRegRead_8f4054d57f9da064
      s u 5#3 4#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_4_6]; simp only [Option.elim]; exact unalloc_lead s u 6#3 4#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_4_7]; simp only [Option.elim]; exact unalloc_lead s u 7#3 4#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_5_0]; simp only [Option.elim]; exact traps_ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417 s
      u 0#3 5#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_5_1]; simp only [Option.elim]; exact traps_ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4 s
      u 1#3 5#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_5_2]; simp only [Option.elim]; exact unalloc_lead s u 2#3 5#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_5_3]; simp only [Option.elim]; exact unalloc_lead s u 3#3 5#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_5_4]; simp only [Option.elim]; exact traps_ID_AA64AFR0_EL1_SysRegRead_d690252709f00b61 s
      u 4#3 5#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_5_5]; simp only [Option.elim]; exact traps_ID_AA64AFR1_EL1_SysRegRead_1072eb4f153853b5 s
      u 5#3 5#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_5_6]; simp only [Option.elim]; exact unalloc_lead s u 6#3 5#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_5_7]; simp only [Option.elim]; exact unalloc_lead s u 7#3 5#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_6_0]; simp only [Option.elim]; exact traps_ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5
      s u 0#3 6#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_6_1]; simp only [Option.elim]; exact traps_ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9
      s u 1#3 6#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_6_2]; simp only [Option.elim]; exact traps_ID_AA64ISAR2_EL1_SysRegRead_c585336ab0c39b5d
      s u 2#3 6#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_6_3]; simp only [Option.elim]; exact unalloc_lead s u 3#3 6#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_6_4]; simp only [Option.elim]; exact unalloc_lead s u 4#3 6#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_6_5]; simp only [Option.elim]; exact unalloc_lead s u 5#3 6#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_6_6]; simp only [Option.elim]; exact unalloc_lead s u 6#3 6#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_6_7]; simp only [Option.elim]; exact unalloc_lead s u 7#3 6#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_7_0]; simp only [Option.elim]; exact traps_ID_AA64MMFR0_EL1_SysRegRead_52d0be9703325603
      s u 0#3 7#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_7_1]; simp only [Option.elim]; exact traps_ID_AA64MMFR1_EL1_SysRegRead_8e0c46321a1a5a47
      s u 1#3 7#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_7_2]; simp only [Option.elim]; exact traps_ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21
      s u 2#3 7#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_7_3]; simp only [Option.elim]; exact traps_ID_AA64MMFR3_EL1_SysRegRead_a84482354ffb3943
      s u 3#3 7#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_7_4]; simp only [Option.elim]; exact traps_ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b
      s u 4#3 7#4 t e2 hsu hel hidst hE2 hhave
  · rw [sel_7_5]; simp only [Option.elim]; exact unalloc_lead s u 5#3 7#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_7_6]; simp only [Option.elim]; exact unalloc_lead s u 6#3 7#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)
  · rw [sel_7_7]; simp only [Option.elim]; exact unalloc_lead s u 7#3 7#4 t e2 hsu hel hidst haa hE2
      hhave (by decide)

end IsaWitness.Std.ArchFacts.C1
