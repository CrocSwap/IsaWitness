/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleAddress
public import IsaWitness.ModelIface.Step.Cycle.Internal.CyclePrefix
public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleFetchScope
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogue
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEntryEpilogue
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! The source-proved readiness frames around decode, exception handling and the cycle epilogue. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace IsaWitness.Std.UserView

/-- Entry to the cycle before fetch alignment and translation scope have been consumed. -/
def CyclePreFetchReady (s : State) : Prop := StepReady s ∧ FetchScope s

theorem cycleExecReady_iff (s : State) : CycleExecReady s ↔ StepReady s ∧ NonSecureCycle s.regs :=
  Iff.rfl

theorem cyclePreFetchReady_iff (s : State) : CyclePreFetchReady s ↔ StepReady s ∧ FetchScope s :=
  Iff.rfl

theorem prefetch_to_exec {s : State} (entry : CyclePreFetchReady s) : CycleExecReady s := by
  obtain ⟨acc, c, _, scope⟩ := entry.2.scope
  have ns := (scope_security scope).2
  obtain ⟨_, facts⟩ := cfgAt_facts scope.cfg
  have noRme := facts.rme
  unfold HaveRME runVal at noRme
  rw [feature_run] at noRme
  have absent := Option.some.inj noRme
  refine ⟨entry.1, absent, ?_⟩
  unfold security0 at ns
  cases has : haveEL s.regs EL3 <;>
    simp only [absent, has, Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true,
               ite_false] at ns
  · contradiction
  · refine ⟨rfl, ?_⟩
    simpa using ns

theorem nonSecure_of_config {s t : Regs} (eq : cycleConfig t = cycleConfig s)
    (before : NonSecureCycle s) : NonSecureCycle t := by
  have features : t.FeatureImpl = s.FeatureImpl :=
    by simpa only [cycleConfig_eq] using congrArg Prod.fst eq
  have scr : Register.SCR_EL3.get t = Register.SCR_EL3.get s :=
    by simpa only [cycleConfig_eq] using congrArg Prod.snd eq
  have feat (f : Feature) : featureAt t f = featureAt s f := by unfold featureAt; rw [features]
  exact ⟨(feat _).trans before.1, by simpa only [haveEL, feat] using before.2.1,
    (congrArg _ scr).trans before.2.2⟩

theorem exec_to_end {s : State} (entry : CycleExecReady s) : CycleEpilogueReady s := by
  have h := entry.1
  have cfg := entry.2
  refine (cycleEpilogueReady_iff s).2 ⟨h.off.speIdle, fun _ => (cycleEndRouting_iff s).2 ?_⟩
  refine ⟨cfg.1, cfg.2.1, cfg.2.2, h.user.noAArch32Above, h.user.aa64el0, ?_, h.off.mdscr.1⟩
  · rw [h.user.el0]
    exact fun disabled => False.elim (el2_ne disabled.symm)

/-- Successful exception routing supplies the epilogue predicate from the actual entry receipt. -/
theorem entry_epilogue_of_exec_at {s t : State} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int}
    (entry : CycleExecReady s)
    (receipt : Exception.Iesb.Receipt Exception.Iesb.entrySub el rec ret off s t)
    (target : el = EL1 ∨ el = EL2 ∨ el = EL3)
    (route : el = EL2 → ∃ u, EL2Enabled () s = .ok true u) : CycleEpilogueReady t := by
  have ready := entry.1
  have cfg := entry.2
  have enable : el = EL2 → el2At s.regs = true := by
    intro goesEL2
    obtain ⟨u, actual⟩ := route goesEL2
    have known := el2_run s.regs ready.user.noAArch32Above ready.user.aa64el0 s rfl
    exact (EStateM.Result.ok.inj (known.symm.trans actual)).1
  exact entry_epilogue_ready_at receipt target cfg.1 cfg.2.1 cfg.2.2 ready.user.noAArch32Above
    ready.user.aa64el0 enable ready.off.mdscr.1 ready.off.speIdle

theorem entry_epilogue_of_exec {s t : State} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int}
    (entry : CycleExecReady s)
    (receipt : Exception.Iesb.Receipt Exception.Iesb.entrySub el rec ret off s t)
    (target : el = EL1 ∨ el = EL2)
    (route : el = EL2 → ∃ u, EL2Enabled () s = .ok true u) : CycleEpilogueReady t :=
  entry_epilogue_of_exec_at entry receipt (target.imp id Or.inl) route

theorem pres_of_success {α : Type} {P : State → Prop} {x : SailM α}
    (success : ∀ s, P s → ∃ a t, x s = .ok a t ∧ P t) : Pres P x := by
  refine (pres_iff P x).2 fun s start => ?_
  obtain ⟨_, _, result, finish⟩ := success s start
  simpa only [result, stateOf] using finish

theorem mid_ready (enc : __InstrEnc) (w : BitVec 32) (s : State) (entry : CycleExecReady s) :
    ∃ t, userMid enc w s = .ok () t ∧ CycleExecReady t := by
  obtain ⟨t, result, ready, cfg⟩ := userMid_ready_config s enc w entry.1
  exact ⟨t, result, ready, nonSecure_of_config cfg entry.2⟩

private theorem handler_ready
    (undef : ∀ s, CycleExecReady s → CycleEpilogueReady (stateOf (AArch64_UndefinedFault () s)))
    (enc : __InstrEnc) (w : BitVec 32) (ex : exception) (s : State) (entry : CycleExecReady s) :
    CycleEpilogueReady (stateOf (execHandler enc w ex s)) := by
  have a64 : UsingAArch32 () s = .ok false s :=
    Exception.usingAArch32_false s entry.1.user.aarch64 (by simp [entry.1.user.aa64el0])
  unfold execHandler
  by_cases trapped : ((IsSEE ex || IsUNDEFINED ex) || IsUNPREDICTABLE ex) = true
  · simpa only [trapped, ite_true, bind, EStateM.bind, a64, Bool.false_eq_true,
                ite_false] using undef s entry
  · rw [ite_eq_right trapped]
    by_cases taken : IsExceptionTaken ex = true
    · rw [ite_eq_left taken]
      exact exec_to_end entry
    · rw [ite_eq_right taken]
      exact exec_to_end entry

/-- The concrete cycle phases. The remaining producers are the released decoder, a fetch
whose view has no word, and the undefined-instruction entry called by the model handler. -/
theorem concrete_cycleInv
    (dec : ∀ (real : Type) [SailReal real] w,
      PresCycleReady CycleExecReady CycleEpilogueReady
          (__DecodeExecute (real := real) .__A64 w : SailM Unit))
    (fetchMissing : ∀ s, CyclePreFetchReady s → fetchWord? s s.regs._PC = none →
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
          ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s))
    (undef : ∀ s, CycleExecReady s → CycleEpilogueReady (stateOf (AArch64_UndefinedFault () s))) :
    CycleInv CyclePreFetchReady CycleExecReady CycleEpilogueReady := by
  apply (cycleInv_iff _ _ _).2
  refine ⟨fun _ h => h.1.off, fun _ h => h.1.user, fun _ h => h.1.cycle, fun _ h => h.1.btt,
    fun _ h => prefetch_to_exec h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, dec, ?_,
    fun _ h => exec_to_end h, handler_ready undef, fun _ h => userEnd_noModelError h⟩
  · intro _ _ _ ready actual
    exact cycleDraws_pres ready actual
  · intro _ _ _ ready actual
    exact takePending_false_ready ready.1 ready.2 actual
  · apply pres_of_success
    intro s ready
    obtain ⟨value, t, result⟩ := userPrefix_ok s ready.1.off ready.1.cycle.edesrZero
    exact ⟨value, t, result, CyclePrefix.userPrefix_ready ready.1 ready.2 result⟩
  · apply pres_of_success
    intro s ready
    obtain ⟨pc, t, result⟩ := userFetchAddr_ok s
    exact ⟨pc, t, result, CycleAddress.userFetchAddr_ready ready.1 ready.2 result⟩
  · intro s pc t ready actual
    exact (CycleAddress.userFetchAddr_ready ready.1 ready.2 actual).2
  · intro pc s ready
    rw [scoped_fetch_pc s ready.2 pc]
    cases actual : fetchWord? s s.regs._PC with
    | none => exact fetchMissing s ready actual
    | some w =>
      obtain ⟨t, result, step, cfg⟩ := fetch_success_ready_config s ready.1 ready.2 w actual
      rw [result, cycleOutcomeReady_ok_iff]
      exact ⟨step, nonSecure_of_config cfg (prefetch_to_exec ready).2⟩
  · intro enc w
    apply pres_of_success
    intro s ready
    obtain ⟨t, result, next⟩ := mid_ready enc w s ready
    exact ⟨(), t, result, next⟩
  · intro enc w s ready
    obtain ⟨_, result, _⟩ := mid_ready enc w s ready
    exact noME_of_ok result
  · apply pres_of_success
    intro s ready
    obtain ⟨t, result, step, cfg⟩ := pmu_ready_config s ready.1 PMU_EVENT_INST_RETIRED
    exact ⟨(), t, result, step, nonSecure_of_config cfg ready.2⟩

end IsaWitness.Std.UserView
end
