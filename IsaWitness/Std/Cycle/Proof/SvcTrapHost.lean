/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SvcTrapEntry

/-! # D386/A40 trap exclusion at the host configuration

With `HCR_EL2.{E2H, TGE} = {1, 1}` (the EL2&0 host regime) `AArch64_CheckForSVCTrap` never takes the fine-grained
SVC trap to EL2: the check returns normally from an EL0 state (`svcTrap_host_lead`), and at the call level it
returns `.ok ()` keeping `CycleExecReady` (`checkSupervisorTrap_host_ok`). So, under this predicate, the trap-side
EC 0x15 entry with return offset 0 does not occur. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 30000
set_option Elab.async false
set_option maxHeartbeats 1500000

public section

/-- The host configuration `(E2H, TGE) = (1, 1)` (the same proposition as pipeline's `Release.SvcHost s`). -/
abbrev SvcHostRegs (s : State) : Prop :=
  _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) = 1#1 ∧
    _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1

/-- **At the host configuration the SVC trap check returns normally.** -/
theorem svcTrap_host_lead (imm : BitVec 16) (s : State) (user : Debug.UserCtx s) (host : SvcHostRegs s) :
    Lead (AArch64_CheckForSVCTrap imm) s (fun next => next = pure ()) := by
  unfold AArch64_CheckForSVCTrap
  refine lr_ex (same_refl' s) (keeps_occ_draw 2409 _ (fun _ _ => ⟨_, rfl⟩) s) fun _ t1 s1 => ?_
  refine lr_ex s1 (keeps_occ_draw 2410 _ (fun _ _ => ⟨_, rfl⟩) t1) fun _ t2 s2 => ?_
  refine lr_ex s2 (keeps_occ_draw 2411 _ (fun _ _ => ⟨_, rfl⟩) t2) fun _ t3 s3 => ?_
  refine lr s3 (rq_feature s .FEAT_FGT) fun _ stable => ?_
  cases fgt : featureAt s.regs .FEAT_FGT
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact lead_refl _ _ _ rfl
  · simp only [↓reduceIte, bind_assoc]
    refine lr stable (rq_read_pstate s) fun _ atEL => ?_
    simp only [user.el0, EL0, beq_self_eq_true, ↓reduceIte, bind_assoc]
    refine lr atEL (svcTrap_usingA64 s user) fun _ inA64 => ?_
    simp only [Bool.not_false, pure_bind, ↓reduceIte, bind_assoc]
    refine lr inA64 (svcTrap_el1A64 s user) fun _ el1A64 => ?_
    simp only [Bool.not_false, ↓reduceIte, bind_assoc]
    refine lr el1A64 (rq_el2Enabled s user.noAArch32Above.2.2) fun _ afterEL2 => ?_
    cases enabled : (el2Enabled s).1
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact lead_refl _ _ _ rfl
    · simp only [↓reduceIte, bind_assoc]
      refine lr afterEL2 (keeps_el2_trapRead s) fun _ instructionTrap => ?_
      cases trapped : (_get_HFGITR_EL2_Type_SVC_EL0 (Register.HFGITR_EL2.get s.regs) == 1#1)
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact lead_refl _ _ _ rfl
      · simp only [↓reduceIte, bind_assoc]
        refine lr instructionTrap (rq_read_hcr s) fun _ hcrRead => ?_
        refine lr hcrRead (rq_read_hcr s) fun _ hcrAgain => ?_
        cases outsideHost : (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) +++
            _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) != 3#2)
        · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
          exact lead_refl _ _ _ rfl
        · rw [host.1, host.2] at outsideHost
          exact absurd outsideHost (by decide)

/-- **Call-level trap exclusion at the host configuration.** -/
theorem checkSupervisorTrap_host_ok (imm : BitVec 16) (s : State) (hExec : CycleExecReady s)
    (host : SvcHostRegs s) :
    ∃ t, AArch64_CheckForSVCTrap imm s = .ok () t ∧ Drive.Same s t ∧ CycleExecReady t := by
  obtain ⟨_, before, hOut, same, hRouted⟩ := svcTrap_host_lead imm s ((cycleExecReady_iff s).1 hExec).1.user host
  subst hOut
  exact ⟨before, hRouted, same, cycleExecReady_of_same hExec same⟩

/-- At the host configuration the trap branch of `checkSupervisorTrap_call_outcome` is impossible. -/
theorem checkSupervisorTrap_host_not_taken (imm : BitVec 16) (s : State) (hExec : CycleExecReady s)
    (host : SvcHostRegs s) (t : State) :
    AArch64_CheckForSVCTrap imm s ≠ .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨u, h, -, -⟩ := checkSupervisorTrap_host_ok imm s hExec host
  rw [h]; intro e; cases e

end
end IsaWitness.Std.Cycle.Proof
