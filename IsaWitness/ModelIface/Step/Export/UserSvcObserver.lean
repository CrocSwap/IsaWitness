/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.SvcDecode
public import IsaWitness.Cycle.Interface.CycleStmt
public import ArmFull.Fn.M0606
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Decode.Handoff.SvcTrapEntryDefs
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.SvcTrapEntry
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSvc
public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.ModelIface.Step.Export.UserSvcObserver
set_option autoImplicit false
private theorem cycleDraws_pending_classes :
    (cycleDraws : SailM InterruptReq) = (do
      let _ ← undefined_bool_at (.site 7639) ()
      let _ ← Halted ()
      let request ← undefined_InterruptReq (.site 7640) ()
      pure (allPendingClasses request)) := rfl
private theorem cycleA64Word_iff {s : State} {word : BitVec 32} :
    cycleA64Word s = some word ↔
      ∃ request pending checked fetched,
        ReachesPending s pending request ∧
        TakePendingInterrupts (allPendingClasses request) pending = .ok false checked ∧
        svcFetchRun checked = .ok (some (.__A64, word)) fetched := by
  constructor
  · intro h
    unfold cycleA64Word at h
    split at h <;> try contradiction
    rename_i discarded afterChoice hchoice
    split at h <;> try contradiction
    rename_i afterHalt hhalt
    split at h <;> try contradiction
    rename_i request pending hrequest
    split at h <;> try contradiction
    rename_i checked hchecked
    split at h <;> try contradiction
    rename_i fetchedWord fetched hfetch
    injection h with hword
    subst fetchedWord
    exact ⟨request, pending, checked, fetched,
      ⟨discarded, afterChoice, afterHalt, hchoice, hhalt, hrequest⟩, hchecked, hfetch⟩
  · rintro ⟨request, pending, checked, fetched,
      ⟨discarded, afterChoice, afterHalt, hchoice, hhalt, hrequest⟩, hchecked, hfetch⟩
    simp only [cycleA64Word, hchoice, hhalt, hrequest, hchecked, hfetch]

private theorem cycleDraws_of_reachesPending {s pending : State} {request : InterruptReq}
    (h : ReachesPending s pending request) :
    cycleDraws s = .ok (allPendingClasses request) pending := by
  obtain ⟨discarded, afterChoice, afterHalt, hchoice, hhalt, hrequest⟩ := h
  rw [cycleDraws_pending_classes]
  simp [bind, EStateM.bind, hchoice, hhalt, hrequest, pure, EStateM.pure]

theorem pendingFalse {s : State} {word : BitVec 32} (h : cycleA64Word s = some word) :
    ∃ req p u, cycleDraws s = .ok req p ∧ TakePendingInterrupts req p = .ok false u := by
  obtain ⟨request, pending, checked, _, draws, run, _⟩ := cycleA64Word_iff.mp h
  exact ⟨_, pending, checked, cycleDraws_of_reachesPending draws, run⟩

end IsaWitness.ModelIface.Step.Export.UserSvcObserver
variable [IsaWitness.ModelIface.Step.StepFacts]
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
private theorem svcTrap_usingA64 (s : State) (user : Debug.UserCtx s) :
    RQ s (UsingAArch32 ()) false := by
  intro t same
  apply keeps_of_run
  exact usingAArch32_false t (same.1 ▸ user.aarch64) (by rw [same.1, user.aa64el0]; rfl)

private theorem svcTrap_el1A64 (s : State) (user : Debug.UserCtx s) :
    RQ s (ELUsingAArch32 EL1) false := by
  intro t same
  have frame := elUsing_frame EL1 t
  refine ⟨(elUsing EL1 t).2, ?_, frame.1, frame.2.1, frame.2.2.2.2.2.2, frame.2.2.1⟩
  rw [elUsing_run EL1 t (by decide), elUsing_false EL1 t (same.1 ▸ user.noAArch32Above) (by decide)]

private theorem keeps_el2_trapRead (s : State) :
    RQ s (readReg Register.HFGITR_EL2 : SailM (BitVec 64)) (Register.HFGITR_EL2.get s.regs) := by
  intro t same
  exact keeps_of_run (by rw [← same.1]; rfl)

theorem hostSvcCheck (imm : BitVec 16) (s : State) (user : Debug.UserCtx s)
    (e2h : _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) = 1#1)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1) :
    Keeps (AArch64_CheckForSVCTrap imm) s () := by
  suffices lead : Lead (AArch64_CheckForSVCTrap imm) s (fun next => next = pure ()) by
    obtain ⟨_, t, rfl, same, run⟩ := lead
    exact ⟨t, run, same⟩
  unfold AArch64_CheckForSVCTrap
  refine lr_ex ⟨rfl, rfl, rfl, rfl⟩
    (keeps_occ_draw 2409 _ (fun _ _ => ⟨_, rfl⟩) s) fun _ t1 s1 => ?_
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
        simp only [e2h, tge]
        exact lead_refl _ _ _ rfl

end IsaWitness.Std.UserView.Decode
