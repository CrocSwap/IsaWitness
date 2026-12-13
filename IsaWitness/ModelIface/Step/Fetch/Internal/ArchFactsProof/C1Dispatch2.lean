/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C1Handlers
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C1Dispatch1
public import IsaWitness.ModelIface.Step.Shims

/-! # C1 allocated-handler traps (part 2/3, split from C1Dispatch for C4 <=60s). -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

@[expose] public section

namespace IsaWitness.Std.ArchFacts.C1
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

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


theorem traps_ID_AA64PFR2_EL1_SysRegRead_c98524f93c119d97 : HandlerTraps
    ID_AA64PFR2_EL1_SysRegRead_c98524f93c119d97 :=
  by
  unfold HandlerTraps ID_AA64PFR2_EL1_SysRegRead_c98524f93c119d97
  handler_tac

theorem traps_ID_AA64SMFR0_EL1_SysRegRead_8f4054d57f9da064 : HandlerTraps
    ID_AA64SMFR0_EL1_SysRegRead_8f4054d57f9da064 :=
  by
  unfold HandlerTraps ID_AA64SMFR0_EL1_SysRegRead_8f4054d57f9da064
  handler_tac

theorem traps_ID_AA64ZFR0_EL1_SysRegRead_dd573310e3efc3be : HandlerTraps
    ID_AA64ZFR0_EL1_SysRegRead_dd573310e3efc3be :=
  by
  unfold HandlerTraps ID_AA64ZFR0_EL1_SysRegRead_dd573310e3efc3be
  handler_tac

theorem traps_ID_AFR0_EL1_SysRegRead_8cb989b34cb8a122 : HandlerTraps
    ID_AFR0_EL1_SysRegRead_8cb989b34cb8a122 :=
  by
  unfold HandlerTraps ID_AFR0_EL1_SysRegRead_8cb989b34cb8a122
  handler_tac

theorem traps_ID_DFR0_EL1_SysRegRead_fd3ff6eac0bbb4f5 : HandlerTraps
    ID_DFR0_EL1_SysRegRead_fd3ff6eac0bbb4f5 :=
  by
  unfold HandlerTraps ID_DFR0_EL1_SysRegRead_fd3ff6eac0bbb4f5
  handler_tac

theorem traps_ID_DFR1_EL1_SysRegRead_de4a2c9fc10617db : HandlerTraps
    ID_DFR1_EL1_SysRegRead_de4a2c9fc10617db :=
  by
  unfold HandlerTraps ID_DFR1_EL1_SysRegRead_de4a2c9fc10617db
  handler_tac

theorem traps_ID_ISAR0_EL1_SysRegRead_24c5894e067c2865 : HandlerTraps
    ID_ISAR0_EL1_SysRegRead_24c5894e067c2865 :=
  by
  unfold HandlerTraps ID_ISAR0_EL1_SysRegRead_24c5894e067c2865
  handler_tac

theorem traps_ID_ISAR1_EL1_SysRegRead_659998c6404a0adc : HandlerTraps
    ID_ISAR1_EL1_SysRegRead_659998c6404a0adc :=
  by
  unfold HandlerTraps ID_ISAR1_EL1_SysRegRead_659998c6404a0adc
  handler_tac

theorem traps_ID_ISAR2_EL1_SysRegRead_b7383eed8683183b : HandlerTraps
    ID_ISAR2_EL1_SysRegRead_b7383eed8683183b :=
  by
  unfold HandlerTraps ID_ISAR2_EL1_SysRegRead_b7383eed8683183b
  handler_tac

theorem traps_ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e : HandlerTraps
    ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e :=
  by
  unfold HandlerTraps ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e
  handler_tac

theorem traps_ID_ISAR4_EL1_SysRegRead_b41d0fd5cce0f813 : HandlerTraps
    ID_ISAR4_EL1_SysRegRead_b41d0fd5cce0f813 :=
  by
  unfold HandlerTraps ID_ISAR4_EL1_SysRegRead_b41d0fd5cce0f813
  handler_tac

theorem traps_ID_ISAR5_EL1_SysRegRead_7b34ff950445f0bc : HandlerTraps
    ID_ISAR5_EL1_SysRegRead_7b34ff950445f0bc :=
  by
  unfold HandlerTraps ID_ISAR5_EL1_SysRegRead_7b34ff950445f0bc
  handler_tac

theorem traps_ID_ISAR6_EL1_SysRegRead_c5d967e39ea7cb96 : HandlerTraps
    ID_ISAR6_EL1_SysRegRead_c5d967e39ea7cb96 :=
  by
  unfold HandlerTraps ID_ISAR6_EL1_SysRegRead_c5d967e39ea7cb96
  handler_tac

theorem traps_ID_MMFR0_EL1_SysRegRead_911dfac1545c3c44 : HandlerTraps
    ID_MMFR0_EL1_SysRegRead_911dfac1545c3c44 :=
  by
  unfold HandlerTraps ID_MMFR0_EL1_SysRegRead_911dfac1545c3c44
  handler_tac


end IsaWitness.Std.ArchFacts.C1
