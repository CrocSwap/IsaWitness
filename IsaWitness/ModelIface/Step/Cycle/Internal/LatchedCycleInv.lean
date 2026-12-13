/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEncoding

import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.UserView

set_option autoImplicit false

structure LatchedCycleInvS (P I E Selected : State → Prop) : Prop where
  off : ∀ t, I t → Debug.Off t
  user : ∀ t, I t → Debug.UserCtx t
  cycle : ∀ t, I t → CycleReady t.regs
  btt : ∀ t, I t → BttNotReset t.regs
  entry : ∀ t, P t → I t
  draws : ∀ t req u, P t → cycleDraws t = .ok req u → P u
  noInterrupt : ∀ req t u, P t → TakePendingInterrupts req t = .ok false u → P u
  prefixK : Pres P userPrefix
  fetchAddrK : Pres P userFetchAddr
  fetchScope : ∀ t pc u, P t → userFetchAddr t = .ok pc u → FetchScope u
  fetchK : ∀ pc t, P t → CycleOutcomeReady I E
      ((__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) t)
  midK : ∀ enc w, Pres I (userMid enc w)
  midQ : ∀ enc w t, I t → NoME (userMid enc w) t
  selected : ∀ pc s w fetched t, P s →
    (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) fetched →
    userMid .__A64 w fetched = .ok () t → Selected t
  decK : ∀ (real : Type) [SailReal real] t, I t → Selected t → ThisInstrA64 t.regs →
    CycleOutcomeReady I E
      ((__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs) : SailM Unit) t)
  pmuK : Pres I (PMUEvent PMU_EVENT_INST_RETIRED)
  toEnd : ∀ t, I t → E t
  handlerE : ∀ enc w ex t, I t → E (stateOf (execHandler enc w ex t))
  endQ : ∀ t, E t → NoME userEnd t


/-- Cycle readiness with decoder preservation restricted to the release
instruction established by the actual fetch and instruction setup. -/
def LatchedCycleInv (P I E Selected : State → Prop) : Prop :=
    (∀ t, I t → Debug.Off t) ∧
    (∀ t, I t → Debug.UserCtx t) ∧
    (∀ t, I t → CycleReady t.regs) ∧
    (∀ t, I t → BttNotReset t.regs) ∧
    (∀ t, P t → I t) ∧
    (∀ t req u, P t → cycleDraws t = .ok req u → P u) ∧
    (∀ req t u, P t → TakePendingInterrupts req t = .ok false u → P u) ∧
    (Pres P userPrefix) ∧
    (Pres P userFetchAddr) ∧
    (∀ t pc u, P t → userFetchAddr t = .ok pc u → FetchScope u) ∧
    (∀ pc t, P t → CycleOutcomeReady I E ((__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) t)) ∧
    (∀ enc w, Pres I (userMid enc w)) ∧
    (∀ enc w t, I t → NoME (userMid enc w) t) ∧
    (∀ pc s w fetched t, P s →
    (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) fetched →
    userMid .__A64 w fetched = .ok () t → Selected t) ∧
    (∀ (real : Type) [SailReal real] t, I t → Selected t → ThisInstrA64 t.regs →
    CycleOutcomeReady I E
    ((__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs) : SailM Unit) t)) ∧
    (Pres I (PMUEvent PMU_EVENT_INST_RETIRED)) ∧
    (∀ t, I t → E t) ∧
    (∀ enc w ex t, I t → E (stateOf (execHandler enc w ex t))) ∧
    (∀ t, E t → NoME userEnd t)


theorem latchedCycleInv_iff (P I E Selected : State → Prop) :
    LatchedCycleInv P I E Selected ↔ (
    (∀ t, I t → Debug.Off t) ∧
    (∀ t, I t → Debug.UserCtx t) ∧
    (∀ t, I t → CycleReady t.regs) ∧
    (∀ t, I t → BttNotReset t.regs) ∧
    (∀ t, P t → I t) ∧
    (∀ t req u, P t → cycleDraws t = .ok req u → P u) ∧
    (∀ req t u, P t → TakePendingInterrupts req t = .ok false u → P u) ∧
    (Pres P userPrefix) ∧
    (Pres P userFetchAddr) ∧
    (∀ t pc u, P t → userFetchAddr t = .ok pc u → FetchScope u) ∧
    (∀ pc t, P t → CycleOutcomeReady I E ((__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) t)) ∧
    (∀ enc w, Pres I (userMid enc w)) ∧
    (∀ enc w t, I t → NoME (userMid enc w) t) ∧
    (∀ pc s w fetched t, P s →
    (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) fetched →
    userMid .__A64 w fetched = .ok () t → Selected t) ∧
    (∀ (real : Type) [SailReal real] t, I t → Selected t → ThisInstrA64 t.regs →
    CycleOutcomeReady I E
    ((__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs) : SailM Unit) t)) ∧
    (Pres I (PMUEvent PMU_EVENT_INST_RETIRED)) ∧
    (∀ t, I t → E t) ∧
    (∀ enc w ex t, I t → E (stateOf (execHandler enc w ex t))) ∧
    (∀ t, E t → NoME userEnd t)) := Iff.rfl

def LatchedCycleInv.toS {P I E Selected : State → Prop} (inv : LatchedCycleInv P I E Selected) :
    LatchedCycleInvS P I E Selected := by
  obtain ⟨off, user, cycle, btt, entry, draws, noInt, pf, addr, scope, fetch, midK,
    midQ, selected, decK, pmu, ending, handler, epilogue⟩ := (latchedCycleInv_iff _ _ _ _).1 inv
  exact ⟨off, user, cycle, btt, entry, draws, noInt, pf, addr, scope, fetch, midK,
    midQ, selected, decK, pmu, ending, handler, epilogue⟩

theorem LatchedCycleInv.entry {P I E Selected : State → Prop}
    (inv : LatchedCycleInv P I E Selected) {t : State}
    (start : P t) : I t :=
  inv.toS.entry t start

theorem LatchedCycleInv.stepReady {P I E Selected : State → Prop}
    (inv : LatchedCycleInv P I E Selected)
    {t : State} (live : I t) : StepReady t :=
  ⟨inv.toS.off t live, inv.toS.user t live, inv.toS.cycle t live, inv.toS.btt t live⟩

/-- At the actual decoder invocation, the recorded word is the fetched word. -/
theorem LatchedCycleInv.decode_ready {real : Type} [SailReal real] {P I E Selected : State → Prop}
    (inv : LatchedCycleInv P I E Selected) {pc : BitVec 64} {s fetched t : State} {word : BitVec 32}
    (start : P s)
        (fetchedWord : (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word)
         fetched)
    (setup : userMid .__A64 word fetched = .ok () t) (execution : I t) :
    CycleOutcomeReady I E ((__DecodeExecute (real := real) .__A64 word : SailM Unit) t) := by
  obtain ⟨encoding, recorded⟩ := userMid_instruction_of_ok word setup
  have outcome := inv.toS.decK real t execution
      (inv.toS.selected pc s word fetched t start fetchedWord setup) encoding
  rwa [recorded] at outcome

/-- A decoder that preserves readiness for all words also preserves the actual latched word. -/
theorem CycleInv.atLatch {P I E : State → Prop} (inv : CycleInv P I E) :
    LatchedCycleInv P I E (fun _ => True) := by
  obtain ⟨off, user, cycle, btt, entry, draws, noInt, pf, address, fetchScope, fetchK,
    midK, midQ, decK, pmuK, toEnd, handlerE, endQ⟩ := (cycleInv_iff _ _ _).1 inv
  exact ⟨off, user, cycle, btt, entry, draws, noInt, pf, address, fetchScope, fetchK,
    midK, midQ, fun _ _ _ _ _ _ _ _ => trivial,
    fun real _ s ready _ _ => decK real _ s ready, pmuK, toEnd, handlerE, endQ⟩

set_option maxHeartbeats 2500000 in
/-- The concrete cycle retains the checked model frames while a release
supplies its prefetch and execution restrictions and the selected decoder. -/
theorem concrete_latched_cycleInv {P Extra Selected : State → Prop}
    (prefetch : ∀ t, P t → CyclePreFetchReady t) (enter : ∀ t, P t → Extra t)
    (noInterrupt : ∀ req s t, P s → TakePendingInterrupts req s = .ok false t → P t)
    (preparedPrefix : Pres P userPrefix) (address : Pres P userFetchAddr)
    (fetchExtra : ∀ s word t, P s →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) t → Extra t)
    (fetchMissing : ∀ s, P s → fetchWord? s s.regs._PC = none →
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s))
    (midExtra : ∀ enc w, Pres Extra (userMid enc w))
    (selected : ∀ pc s w fetched t, P s →
      (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) fetched →
      userMid .__A64 w fetched = .ok () t → Selected t)
    (decode : ∀ (real : Type) [SailReal real] t, CycleExecReady t ∧ Extra t →
      Selected t → ThisInstrA64 t.regs →
      CycleOutcomeReady (fun u => CycleExecReady u ∧ Extra u) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs) : SailM Unit)
         t))
    (pmuExtra : Pres Extra (PMUEvent PMU_EVENT_INST_RETIRED))
    (undef : ∀ s, CycleExecReady s ∧ Extra s →
      CycleEpilogueReady (stateOf (AArch64_UndefinedFault () s))) :
    LatchedCycleInv P (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady Selected := by
  apply (latchedCycleInv_iff _ _ _ _).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, noInterrupt, preparedPrefix, address, ?_, ?_, ?_, ?_, selected,
          decode, ?_, ?_, ?_, ?_⟩
  · exact fun _ h => h.1.1.off
  · exact fun _ h => h.1.1.user
  · exact fun _ h => h.1.1.cycle
  · exact fun _ h => h.1.1.btt
  · exact fun t h => ⟨prefetch_to_exec (prefetch t h), enter t h⟩
  · exact fun _ _ _ h result => cycleDraws_pres h result
  · intro s pc t start actual
    obtain ⟨step, scope⟩ := (cyclePreFetchReady_iff s).1 (prefetch s start)
    exact (CycleAddress.userFetchAddr_ready step scope actual).2
  · intro pc s start
    have base := prefetch s start
    obtain ⟨step, scope⟩ := (cyclePreFetchReady_iff s).1 base
    rw [scoped_fetch_pc s scope pc]
    cases actual : fetchWord? s s.regs._PC with
    | none => exact fetchMissing s start actual
    | some word =>
      obtain ⟨t, result, after, cfg⟩ := fetch_success_ready_config s step scope word actual
      rw [result, cycleOutcomeReady_ok_iff]
      exact ⟨⟨after, nonSecure_of_config cfg (prefetch_to_exec base).2⟩, fetchExtra s word t start result⟩
  · intro enc word
    apply pres_of_success
    intro s ready
    obtain ⟨t, result, finish⟩ := mid_ready enc word s ready.1
    exact ⟨(), t, result, finish, pres_ok (midExtra enc word) ready.2 result⟩
  · intro enc w s ready
    obtain ⟨_, result, _⟩ := mid_ready enc w s ready.1
    exact noME_of_ok result
  · apply pres_of_success
    intro s ready
    obtain ⟨t, result, step, cfg⟩ := pmu_ready_config s ready.1.1 PMU_EVENT_INST_RETIRED
    exact ⟨(), t, result, ⟨step, nonSecure_of_config cfg ready.1.2⟩, pres_ok pmuExtra ready.2 result⟩
  · exact fun _ h => exec_to_end h.1
  · intro enc w ex s ready
    have a64 : UsingAArch32 () s = .ok false s :=
      Exception.usingAArch32_false s ready.1.1.user.aarch64 (by simp [ready.1.1.user.aa64el0])
    unfold execHandler
    by_cases trapped : ((IsSEE ex || IsUNDEFINED ex) || IsUNPREDICTABLE ex) = true
    · simpa only [trapped, ite_true, bind, EStateM.bind, a64, Bool.false_eq_true,
                  ite_false] using undef s ready
    · rw [ite_eq_right trapped]
      by_cases taken : IsExceptionTaken ex = true
      · rw [ite_eq_left taken]
        exact exec_to_end ready.1
      · rw [ite_eq_right taken]
        exact exec_to_end ready.1
  · exact fun _ h => userEnd_noModelError h

end IsaWitness.Std.UserView
end
