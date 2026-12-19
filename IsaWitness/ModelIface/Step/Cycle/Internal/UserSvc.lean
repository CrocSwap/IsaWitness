/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.UserSvc
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.CyclePending
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBtt

public noncomputable section

/-! # User Lane L1 Step Proof: SVC cycle word observer facts -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.ModelIface.Step.Cycle.Internal.UserSvc
set_option autoImplicit false

private theorem cycleDraws_pending_classes :
    (cycleDraws : SailM InterruptReq) = (do
      let _ ← undefined_bool_at (.site 7639) ()
      let _ ← Halted ()
      let request ← undefined_InterruptReq (.site 7640) ()
      pure (allPendingClasses request)) := rfl

private theorem ite_bind_sail {α β : Type} (c : Bool) (t e : SailM α) (k : α → SailM β) :
    ((if c then t else e) >>= k) = (if c then t >>= k else e >>= k) := by
  cases c <;> rfl

private theorem svcFetchRun_eq :
    svcFetchRun = (do
      let _ ← userPrefixA
      let status ← readReg Register.EDESR
      if !IsZero status then pure none
      else
        let pc ← userFetchAddr
        let fetched ← __FetchInstr pc
        pure (some fetched)) := by
  simp only [svcFetchRun, userPrefixA, userFetchAddr, bind_assoc, pure_bind, ite_bind_sail]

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

private theorem runSome {α : Type} {action : SailM α} {s t : State} {value : α}
    (h : (do let v ← action; pure (some v) : SailM (Option α)) s = .ok (some value) t) :
    action s = .ok value t := by
  rcases hrun : action s with ⟨result, completed⟩ | ⟨error, failed⟩
  · simp [bind, EStateM.bind, hrun, pure, EStateM.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · simp [bind, EStateM.bind, hrun] at h

private theorem svcFetchRun_some [IsaWitness.ModelIface.Step.StepFacts]
    {s fetchedState : State} {fetched : __InstrEnc × BitVec 32}
    (h : svcFetchRun s = .ok (some fetched) fetchedState) :
    ∃ drawn prefixState,
      userPrefix s = .ok drawn prefixState ∧
      ((userFetchAddr >>= __FetchInstr) : SailM (__InstrEnc × BitVec 32)) prefixState =
        .ok fetched fetchedState := by
  rw [svcFetchRun_eq] at h
  rcases hprefix : userPrefixA s with ⟨drawn, afterPrefix⟩ | ⟨error, failed⟩
  · rcases hread : (readReg Register.EDESR : SailM (BitVec 32)) afterPrefix with
      ⟨status, afterRead⟩ | ⟨error, failed⟩
    · by_cases hdebug : (!IsZero status) = true
      · simp [bind, EStateM.bind, hprefix, hread, hdebug, pure, EStateM.pure] at h
      · have prefixOk : userPrefix s = .ok drawn afterRead := by
          change StepInt.userPrefix s = _; rw [userPrefix_split]
          simp [bind, EStateM.bind, hprefix, hread, hdebug, pure, EStateM.pure]
        refine ⟨drawn, afterRead, prefixOk, ?_⟩
        apply runSome
        simp only [bind_assoc]
        simpa [bind, EStateM.bind, hprefix, hread, hdebug] using h
    · simp [bind, EStateM.bind, hprefix, hread] at h
  · simp [bind, EStateM.bind, hprefix] at h

theorem facts_inst [IsaWitness.ModelIface.Step.StepFacts] :
    IsaWitness.ModelIface.Step.UserSvc.Facts where
  cycleA64Word_interrupt := by
    intro s p t req draw taken
    cases e : cycleA64Word s with
    | none => rfl
    | some w =>
      obtain ⟨_, _, _, _, h, no, _⟩ := cycleA64Word_iff.mp e
      cases draw.symm.trans (cycleDraws_of_reachesPending h)
      cases taken.symm.trans no
  s1_regs_eq_of_takePending := by
    intro s s0 s1 req a64 draw pend
    have hs0 : s0 = s := cycleDraws_state draw
    subst hs0
    exact (takePending_false_same a64 pend).1
  cycleA64Word_fetch_parts := by
    intro s s0 s1 s3 x req drawn w draw pend pref addr observed
    obtain ⟨_, _, _, f, h, no, fetched⟩ := cycleA64Word_iff.mp observed
    cases draw.symm.trans (cycleDraws_of_reachesPending h)
    cases pend.symm.trans no
    obtain ⟨_, _, pre, fetchEq⟩ := svcFetchRun_some fetched
    cases pref.symm.trans pre
    refine ⟨f, ?_⟩
    simpa only [bind, EStateM.bind, addr] using fetchEq

end IsaWitness.ModelIface.Step.Cycle.Internal.UserSvc
