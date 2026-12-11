/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEncoding
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
namespace IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

private theorem presCycleReady_of_pres {α : Type} {I E : State → Prop} {x : SailM α}
    (h : Pres I x) (endReady : ∀ t, I t → E t) : PresCycleReady I E x := by
  intro s ready
  have kept := h s ready
  rcases result : x s with ⟨v, t⟩ | ⟨e, t⟩
  · simpa only [result, CycleOutcomeReady, Kit.Core.ObservationFrame.stateOf] using kept
  · have it : I t := by
      simpa only [result, Kit.Core.ObservationFrame.stateOf] using kept
    cases e <;> simp only [CycleOutcomeReady]
    all_goals first | exact it | (split <;> first | exact endReady t it | exact it)

private theorem cycleOutcomeReady_bind {α β : Type} {P I E : State → Prop}
    {x : SailM α} {f : α → SailM β} {s : State} (entry : ∀ t, P t → I t)
    (h : CycleOutcomeReady P E (x s))
    (hf : ∀ a t, x s = .ok a t → P t → CycleOutcomeReady I E (f a t)) : CycleOutcomeReady I E ((x >>= f) s) := by
  show CycleOutcomeReady I E (EStateM.bind x f s)
  unfold EStateM.bind
  cases outcome : x s with
  | ok a t => exact hf a t outcome (by simpa only [outcome, CycleOutcomeReady] using h)
  | error e t =>
    rw [outcome] at h
    cases e <;> simp only [CycleOutcomeReady] at h ⊢
    all_goals first
      | exact entry t h
      | (split <;> rename_i taken <;> simp only [taken, ite_true] at h
          <;> first | exact h | exact entry t h)

private theorem execHandler_exceptionTaken (enc : __InstrEnc) (w : BitVec 32) (e : exception)
    (t : State) (taken : IsExceptionTaken e = true) : execHandler enc w e t = .ok () t := by
  cases e <;> simp [IsExceptionTaken] at taken
  rfl

variable {real : Type} [SailReal real]

/-- User-body model-error exclusion needs a decoder proof for the word that
the actual fetch and setup phase installed in the instruction register. -/
theorem userBody_noME_of_latched_decoder {P I E : State → Prop} (hR' : CycleInv P I E)
    (hDec : ∀ t, I t → ThisInstrA64 t.regs →
      NoME (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs)) t)
    (hExc' : ExcEntryNoME I) (t : State) (pt : P t) : NoME (userBody (real := real)) t := by
  obtain ⟨off, user, cycle, _, entry, _, _, prefixK, fetchAddrK, fetchScope, fetchK, midK,
    midQ, decK, pmuK, toEnd, handlerE, endQ⟩ := (cycleInv_iff P I E).1 hR'
  obtain ⟨handler, fetchFault⟩ := (excEntryNoME_iff I).1 hExc'
  unfold userBody
  have it := entry t pt
  obtain ⟨d0, t0, h0⟩ := userPrefix_ok t (off t it) (cycle t it).edesrZero
  refine noME_bind (noME_of_ok h0) fun d t3 h3 => ?_
  have p3 : P t3 := pres_ok prefixK pt h3
  have innerK (s : State) (ps : P s) : CycleOutcomeReady I E ((do
      let pc ← userFetchAddr
      let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
      userMid fetched.1 fetched.2
      (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
      PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) s) := by
    have address := presCycleReady_of_pres fetchAddrK (fun u pu => toEnd u (entry u pu)) s ps
    refine cycleOutcomeReady_bind entry address fun pc u addr pu => ?_
    have scope := fetchScope s pc u ps addr
    refine cycleOutcomeReady_bind (fun _ h => h) (fetchK pc u pu) fun fetched v actual iv => ?_
    obtain ⟨enc, opcode⟩ := fetched
    have a64 := scoped_fetch_encoding scope actual
    subst enc
    refine cycleOutcomeReady_bind (fun _ h => h)
      (presCycleReady_of_pres (midK .__A64 opcode) toEnd v iv) fun _ w _ iw => ?_
    exact cycleOutcomeReady_bind (fun _ h => h) (decK real opcode w iw) fun _ z _ iz =>
      presCycleReady_of_pres pmuK toEnd z iz
  refine noME_bind (noME_tryCatch ?_ ?_) fun _ t4 h4 => endQ t4 ?_
  · obtain ⟨pc0, t50, h50⟩ := userFetchAddr_ok t3
    refine noME_bind (noME_of_ok h50) fun pc t5 h5 => ?_
    have p5 : P t5 := pres_ok fetchAddrK p3 h5
    have scope := fetchScope t3 pc t5 p3 h5
    have hpc := userFetchAddr_val h5
    subst hpc
    refine noME_bind ?_ fun f t6 h6 => ?_
    · cases hw : fetchWord? t5 t5.regs._PC with
      | none => exact fetchFault t5 (entry t5 p5) scope hw
      | some w =>
        obtain ⟨u, -, -, -, hf, -⟩ := fetchProducer t5 scope w hw
        exact noME_of_ok hf
    obtain ⟨enc, opcode⟩ := f
    have a64 := scoped_fetch_encoding scope h6
    subst enc
    have i6 : I t6 := by simpa only [h6, CycleOutcomeReady] using fetchK t5.regs._PC t5 p5
    refine noME_bind (midQ .__A64 opcode t6 i6) fun normal t7 h7 => ?_
    cases normal
    have i7 : I t7 := pres_ok (midK .__A64 opcode) i6 h7
    obtain ⟨encoding, recorded⟩ := userMid_instruction_of_ok opcode h7
    have decoder := hDec t7 i7 encoding
    rw [recorded] at decoder
    refine noME_bind decoder fun _ t8 h8 => ?_
    have i8 : I t8 := presCycleReady_ok (decK real opcode) i7 h8
    obtain ⟨u, hu, -⟩ := Debug.Off.pmu_quiet t8 (off t8 i8) (user t8 i8) PMU_EVENT_INST_RETIRED
    exact noME_of_ok hu
  · intro ex t' he
    have atError := innerK t3 p3
    rw [he] at atError
    by_cases taken : IsExceptionTaken ex = true
    · exact noME_of_ok (execHandler_exceptionTaken d.1 d.2 ex t' taken)
    · exact handler _ _ ex t' (by simpa only [CycleOutcomeReady, ite_eq_right taken] using atError)
  · rcases tryCatch_ok h4 with hb | ⟨ex, t', hb, hh⟩
    · exact toEnd t4 (by simpa only [hb, CycleOutcomeReady] using innerK t3 p3)
    · have atError := innerK t3 p3
      rw [hb] at atError
      by_cases taken : IsExceptionTaken ex = true
      · have same := execHandler_exceptionTaken d.1 d.2 ex t' taken
        rw [same] at hh
        have ht : t' = t4 := (EStateM.Result.ok.inj hh).2
        rw [← ht]
        simpa only [CycleOutcomeReady, ite_eq_left taken] using atError
      · have kept : I t' := by simpa only [CycleOutcomeReady, ite_eq_right taken] using atError
        have ready := handlerE d.1 d.2 ex t' kept
        rwa [hh] at ready

/-- Model-error exclusion for one ISA cycle with its actual latched decoder. -/
theorem cycle_noModelError_of_latched_decoder {P I E : State → Prop} (hR' : CycleInv P I E)
    (hDec : ∀ t, I t → ThisInstrA64 t.regs →
      NoME (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs)) t)
    (hExc : ExcEntryNoME I) (hInt : IntEntryNoME I) (hSE : NoSErrorStep (real := real) P) (s : State) (hs : P s) :
    NoME (__TopLevel (real := real) () : SailM Unit) s := by
  obtain ⟨off, _, _, btt, entry, draws, noInterrupt, _⟩ := (cycleInv_iff P I E).1 hR'
  have hoff := off s (entry s hs)
  unfold NoME
  rw [topLevel_userBody cycleSplit userStep s hoff]
  show NoME _ s
  obtain ⟨r0, t0, h0⟩ := cycleDraws_ok s hoff
  refine noME_bind (noME_of_ok h0) fun req t1 h1 => ?_
  have i1 := draws s req t1 hs h1
  refine noME_tryCatch ?_ fun u t hu => topHandler_noME u t fun b hb => by
    subst hb; exact (noSErrorStep_iff P).1 hSE s req t1 hs h1 b t (by rw [cycleTry_eq]; exact hu)
  refine noME_bind (hInt req t1 (entry t1 i1)) fun taken t2 h2 => ?_
  cases taken
  · have i2 := noInterrupt req t1 t2 i1 h2
    have hb : (BEq.beq (Register.Branchtypetaken.get t2.regs) BranchType.BranchType_RESET) = false := by
      have h := btt t2 (entry t2 i2)
      unfold BttNotReset at h
      revert h
      show ¬Register.Branchtypetaken.get t2.regs = _ → _
      cases Register.Branchtypetaken.get t2.regs <;> intro h <;> first | rfl | exact absurd rfl h
    refine noME_bind (noME_of_ok (u := t2) (v := t2.regs.Branchtypetaken) rfl) fun w t3 h3 => ?_
    injection h3 with hw ht
    subst hw ht
    rw [show (Register.Branchtypetaken.get t2.regs == BranchType.BranchType_RESET) = false from hb]
    simp only [Bool.false_eq_true, ite_false]
    exact userBody_noME_of_latched_decoder hR' hDec hExc t2 i2
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    exact noME_pure _ _

end IsaWitness.Std.UserView
end
