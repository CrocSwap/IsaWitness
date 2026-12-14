/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C1Handlers
public import IsaWitness.ModelIface.Step.Shims

/-! # C1 allocated-handler traps (part 1/3, split from C1Dispatch for C4 <=60s). -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

@[expose] public section

namespace IsaWitness.Std.ArchFacts.C1
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

def HandlerTraps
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
local macro "hsimp" : tactic => `(tactic| (try simp (config := { decide := true }) only [
  ite_true, ite_false,
  Bool.false_eq_true, pure_bind, bind_assoc, Bool.true_and, Bool.false_and, Bool.and_true,
      Bool.and_false,
  Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, hel, hidst, hT, EL0, EL1, EL2, EL3, bne,
  Bool.not_true, Bool.not_false, IsaWitness.Std.pstate_get, beq_self_eq_true]))

set_option hygiene false in
local macro "hstep" : tactic => `(tactic| first
  | (with_reducible refine trap_at s _ (by assumption) _ _ _ (by first | rfl | decide) hel ?_ hhave
     unfold el0TrapTarget; simp only [hT]; decide)
  | (with_reducible refine lr (by assumption) (rq_readReg s _) fun _ _ => ?_)
  | (with_reducible refine lr (by assumption) (rq_feature s _) fun _ _ => ?_)
  | (with_reducible refine lr (by assumption) hE2 fun _ _ => ?_)
  | (with_reducible refine lr (by assumption) (rq_pure s _) fun _ _ => ?_))

set_option hygiene false in
local macro "handler_tac" : tactic => `(tactic| (
  intro s u op2 crm t e2 hsu hel hidst hE2 hhave
  obtain ⟨tge, hT⟩ : ∃ tge, _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = tge := ⟨_, rfl⟩
  rcases (by decide : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1) tge with rfl | rfl <;> cases e2 <;>
    repeat (hsimp; hstep)))


theorem traps_ID_AA64AFR0_EL1_SysRegRead_d690252709f00b61 : HandlerTraps
    ID_AA64AFR0_EL1_SysRegRead_d690252709f00b61 :=
  by
  unfold HandlerTraps ID_AA64AFR0_EL1_SysRegRead_d690252709f00b61
  handler_tac

theorem traps_ID_AA64AFR1_EL1_SysRegRead_1072eb4f153853b5 : HandlerTraps
    ID_AA64AFR1_EL1_SysRegRead_1072eb4f153853b5 :=
  by
  unfold HandlerTraps ID_AA64AFR1_EL1_SysRegRead_1072eb4f153853b5
  handler_tac

theorem traps_ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417 : HandlerTraps
    ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417 :=
  by
  unfold HandlerTraps ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417
  handler_tac

theorem traps_ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4 : HandlerTraps
    ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4 :=
  by
  unfold HandlerTraps ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4
  handler_tac

theorem traps_ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5 : HandlerTraps
    ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5 :=
  by
  unfold HandlerTraps ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5
  handler_tac

theorem traps_ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9 : HandlerTraps
    ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9 :=
  by
  unfold HandlerTraps ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9
  handler_tac

theorem traps_ID_AA64ISAR2_EL1_SysRegRead_c585336ab0c39b5d : HandlerTraps
    ID_AA64ISAR2_EL1_SysRegRead_c585336ab0c39b5d :=
  by
  unfold HandlerTraps ID_AA64ISAR2_EL1_SysRegRead_c585336ab0c39b5d
  handler_tac

theorem traps_ID_AA64MMFR0_EL1_SysRegRead_52d0be9703325603 : HandlerTraps
    ID_AA64MMFR0_EL1_SysRegRead_52d0be9703325603 :=
  by
  unfold HandlerTraps ID_AA64MMFR0_EL1_SysRegRead_52d0be9703325603
  handler_tac

theorem traps_ID_AA64MMFR1_EL1_SysRegRead_8e0c46321a1a5a47 : HandlerTraps
    ID_AA64MMFR1_EL1_SysRegRead_8e0c46321a1a5a47 :=
  by
  unfold HandlerTraps ID_AA64MMFR1_EL1_SysRegRead_8e0c46321a1a5a47
  handler_tac

theorem traps_ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21 : HandlerTraps
    ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21 :=
  by
  unfold HandlerTraps ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21
  handler_tac

theorem traps_ID_AA64MMFR3_EL1_SysRegRead_a84482354ffb3943 : HandlerTraps
    ID_AA64MMFR3_EL1_SysRegRead_a84482354ffb3943 :=
  by
  unfold HandlerTraps ID_AA64MMFR3_EL1_SysRegRead_a84482354ffb3943
  handler_tac

theorem traps_ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b : HandlerTraps
    ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b :=
  by
  unfold HandlerTraps ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b
  handler_tac

theorem traps_ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe : HandlerTraps
    ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe :=
  by
  unfold HandlerTraps ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe
  handler_tac

theorem traps_ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23 : HandlerTraps
    ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23 :=
  by
  unfold HandlerTraps ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23
  handler_tac


end IsaWitness.Std.ArchFacts.C1
