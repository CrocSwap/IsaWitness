/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C1Trap
public import IsaWitness.ModelIface.Step.Shims

/-!
# C1: the trap step of the allocated feature-ID handlers

`trap_at`: the System-register trap from any state of the root's class, to the computed target. Each
    of the 42 allocated handlers of the feature-ID space reads some registers, then at EL0 with
        FEAT_IDST
calls `AArch64_SystemAccessTrap` (EL2 if EL2 is enabled and `HCR_EL2.TGE = 1`, else EL1) with EC
    0x18.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

public section

namespace IsaWitness.Std.ArchFacts.C1
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- The trap from any state of the root's class, to the computed target. -/
theorem trap_at (s t : State) (hst : Same s t) (e2 : Bool) (tg : BitVec 2) (ec : Int)
    (hec : ec = 24)
    (hel : s.regs.PSTATE.EL = 0#2) (htg : tg = el0TrapTarget e2 (Register.HCR_EL2.get s.regs))
    (hhave : Regime.haveEL s.regs (el0TrapTarget e2 (Register.HCR_EL2.get s.regs)) = true) :
    Lead (AArch64_SystemAccessTrap tg ec) t (fun next => ∃ record,
      record.exceptype = .Exception_SystemRegisterTrap ∧
      record.syndrome = issOf (Register.«__ThisInstr».get s.regs) ∧
      next = AArch64_TakeException (el0TrapTarget e2 (Register.HCR_EL2.get s.regs)) record
          s.regs._PC 0) := by
  subst htg
  have ne : el0TrapTarget e2 (Register.HCR_EL2.get s.regs) ≠ EL0 := by
    unfold el0TrapTarget; split <;> decide
  have h := trap24_lead (el0TrapTarget e2 (Register.HCR_EL2.get s.regs)) ec t hec
    (by rw [hst.1]; exact hel) ne (by rw [hst.1]; exact hhave)
  rw [hst.1] at h
  exact h

set_option hygiene false in
local macro "hsimp" : tactic => `(tactic| (try simp (config := { decide := true }) only [
  ite_true, ite_false,
  Bool.false_eq_true, pure_bind, bind_assoc, Bool.true_and, Bool.false_and, Bool.and_true,
      Bool.and_false,
  Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, hel, hidst, hT, EL0, EL1, EL2, EL3, bne,
  Bool.not_true, Bool.not_false, IsaWitness.Std.pstate_get, beq_self_eq_true]))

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

end IsaWitness.Std.ArchFacts.C1
