/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C1Handlers
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C1Dispatch1
public import IsaWitness.ModelIface.Step.Shims

/-! # C1 allocated-handler traps (part 3/3, split from C1Dispatch for C4 <=60s). -/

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


theorem traps_ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb : HandlerTraps
    ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb :=
  by
  unfold HandlerTraps ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb
  handler_tac

theorem traps_ID_MMFR2_EL1_SysRegRead_8d15523f6def058f : HandlerTraps
    ID_MMFR2_EL1_SysRegRead_8d15523f6def058f :=
  by
  unfold HandlerTraps ID_MMFR2_EL1_SysRegRead_8d15523f6def058f
  handler_tac

theorem traps_ID_MMFR3_EL1_SysRegRead_a9cd04d27834c148 : HandlerTraps
    ID_MMFR3_EL1_SysRegRead_a9cd04d27834c148 :=
  by
  unfold HandlerTraps ID_MMFR3_EL1_SysRegRead_a9cd04d27834c148
  handler_tac

theorem traps_ID_MMFR4_EL1_SysRegRead_f8caea53c1015428 : HandlerTraps
    ID_MMFR4_EL1_SysRegRead_f8caea53c1015428 :=
  by
  unfold HandlerTraps ID_MMFR4_EL1_SysRegRead_f8caea53c1015428
  handler_tac

theorem traps_ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6 : HandlerTraps
    ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6 :=
  by
  unfold HandlerTraps ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6
  handler_tac

theorem traps_ID_PFR0_EL1_SysRegRead_51a48b3c62008265 : HandlerTraps
    ID_PFR0_EL1_SysRegRead_51a48b3c62008265 :=
  by
  unfold HandlerTraps ID_PFR0_EL1_SysRegRead_51a48b3c62008265
  handler_tac

theorem traps_ID_PFR1_EL1_SysRegRead_0333fe2887e1adfd : HandlerTraps
    ID_PFR1_EL1_SysRegRead_0333fe2887e1adfd :=
  by
  unfold HandlerTraps ID_PFR1_EL1_SysRegRead_0333fe2887e1adfd
  handler_tac

theorem traps_ID_PFR2_EL1_SysRegRead_d9584bfc0ea04005 : HandlerTraps
    ID_PFR2_EL1_SysRegRead_d9584bfc0ea04005 :=
  by
  unfold HandlerTraps ID_PFR2_EL1_SysRegRead_d9584bfc0ea04005
  handler_tac

theorem traps_MIDR_EL1_SysRegRead_5aac357d91bc3b98 : HandlerTraps
    MIDR_EL1_SysRegRead_5aac357d91bc3b98 :=
  by
  unfold HandlerTraps MIDR_EL1_SysRegRead_5aac357d91bc3b98
  handler_tac

theorem traps_MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3 : HandlerTraps
    MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3 :=
  by
  unfold HandlerTraps MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3
  handler_tac

theorem traps_MVFR1_EL1_SysRegRead_ac66b9abd61faeb2 : HandlerTraps
    MVFR1_EL1_SysRegRead_ac66b9abd61faeb2 :=
  by
  unfold HandlerTraps MVFR1_EL1_SysRegRead_ac66b9abd61faeb2
  handler_tac

theorem traps_MVFR2_EL1_SysRegRead_56cfaa06768c8d8a : HandlerTraps
    MVFR2_EL1_SysRegRead_56cfaa06768c8d8a :=
  by
  unfold HandlerTraps MVFR2_EL1_SysRegRead_56cfaa06768c8d8a
  handler_tac

theorem traps_REVIDR_EL1_SysRegRead_ec0a78562653e4de : HandlerTraps
    REVIDR_EL1_SysRegRead_ec0a78562653e4de :=
  by
  unfold HandlerTraps REVIDR_EL1_SysRegRead_ec0a78562653e4de
  handler_tac

theorem traps_VMPIDR_EL2_SysRegRead_6d0c680fdfd4837e : HandlerTraps
    VMPIDR_EL2_SysRegRead_6d0c680fdfd4837e :=
  by
  unfold HandlerTraps VMPIDR_EL2_SysRegRead_6d0c680fdfd4837e
  handler_tac


end IsaWitness.Std.ArchFacts.C1
