/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleUsable
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBtt
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
public import IsaWitness.ModelIface.Step.Fetch.Internal.Fetch
public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleFetchEncoding
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.Pmu
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopOk
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame
public import IsaWitness.ModelIface.Core.Tools.FootprintProjection
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! # Cycle-wide model-error exclusion (L1 item 3, conditional assembly)

`NoME x t`: `x` run from `t` ends normally or with an architectural exception, never in a
    model-internal error.
`cycle_noModelError` assembles one `__TopLevel` step from the proved frames
    (`cycleDraws_ok`, `userPrefix_ok`,
`userFetchAddr_ok`, the scoped fetch producer,
    `Debug.Off.pmu_quiet`) and four named hypothesis bundles, each an
existing open L1 obligation: `CycleInv` (readiness carried across the cycle frames, item 8),
    per-form decode-execute
(item 1), `ExcEntryNoME` (exception entry, item 6) and `IntEntryNoME` (interrupt entry). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt

/-- `x` run from `t` does not end in a model-internal error (it ends normally or with an
    architectural exception). -/
def NoME {α : Type} (x : SailM α) (t : State) : Prop := (Outcome.of (x t)).isSome

theorem noME_iff {α : Type} {x : SailM α} {t : State} :
    NoME x t ↔ ∀ e u, x t = .error e u → ∃ v, e = .User v := by
  unfold NoME
  rcases h : x t with ⟨v, u⟩ | ⟨e, u⟩
  · simp [Outcome.of]
  · cases e <;> simp [Outcome.of]

theorem noME_of_ok {α : Type} {x : SailM α} {t u : State} {v : α}
    (h : x t = .ok v u) : NoME x t := by
  simp [NoME, h, Outcome.of]

theorem noME_bind {α β : Type} {x : SailM α} {f : α → SailM β} {s : State} (hx : NoME x s)
    (hf : ∀ v t, x s = .ok v t → NoME (f v) t) : NoME (x >>= f) s := by
  revert hx hf
  unfold NoME
  show _ → _ → (Outcome.of (EStateM.bind x f s)).isSome
  unfold EStateM.bind
  rcases h : x s with ⟨v, t⟩ | ⟨e, t⟩
  · intro _ hf; exact hf v t rfl
  · intro hx _; cases e <;> simp_all [Outcome.of]

theorem noME_tryCatch {α : Type} {x : SailM α} {h : exception → SailM α} {s : State} (hx : NoME x s)
    (hh : ∀ u t, x s = .error (.User u) t → NoME (h u) t) : NoME (sailTryCatch x h) s := by
  revert hx hh
  unfold NoME
  show _ → _ → (Outcome.of (PreSail.sailTryCatch x h s)).isSome
  simp only [PreSail.sailTryCatch, EStateM.tryCatch]
  rcases hr : x s with ⟨v, t⟩ | ⟨e, t⟩
  · intro hx _; simpa [hr] using hx
  · intro hx hh
    cases e with
    | User u => exact hh u t rfl
    | _ => simp [Outcome.of] at hx

theorem noME_ite {α : Type} {c : Prop} [Decidable c] {x y : SailM α} {s : State} (hx : c → NoME x s)
    (hy : ¬c → NoME y s) : NoME (if c then x else y) s := by
  split <;> simp_all

theorem noME_pure {α : Type} (a : α) (s : State) : NoME (pure a : SailM α) s := noME_of_ok rfl

theorem noME_throwUser {α : Type} (u : exception) (s : State) : NoME (sailThrow u : SailM α) s := by
  simp [NoME, sailThrow, PreSail.sailThrow, Outcome.of, EStateM.throw]

theorem thisInstrAddr64_ok (t : State) : (ThisInstrAddr 64 : SailM (BitVec 64)) t = .ok
    (Sail.BitVec.castWidth
    (Sail.BitVec.extractLsb t.regs._PC (Sail.Int.toNatChecked ((64 : Int) -i 1)) 0)) t := by
  simp only [ThisInstrAddr, ArmFull.assert, beq_self_eq_true, ite_true, pure_bind, bind,
             EStateM.bind, pure,
    EStateM.pure]
  rfl

theorem userFetchAddr_ok (t : State) : ∃ v u, (userFetchAddr : SailM (BitVec 64)) t = .ok v u := by
  unfold userFetchAddr
  simp only [bind, EStateM.bind]
  split <;> rename_i h <;> simp_all
      [PreSail.readReg_apply, pure, EStateM.pure, writeReg, PreSail.writeReg] <;>
    first | exact ⟨_, _, thisInstrAddr64_ok _⟩ | skip
  all_goals (split at h <;> simp [EStateM.bind, EStateM.pure, PreSail.readReg_apply] at h)

theorem userPrefix_ok (s : State) (hoff : Debug.Off s) (hz : EdesrZero s.regs) :
    ∃ v t, (userPrefix : SailM (__InstrEnc × BitVec 32)) s = .ok v t := by
  obtain ⟨w, hw, -⟩ := hoff.noHalt.edscr
  rw [userPrefix_split]
  have hA : ∃ r t, (userPrefixA : SailM (__InstrEnc × BitVec 32)) s = .ok r t := by
    simp only [userPrefixA, bind, EStateM.bind, undefined___InstrEnc, internal_pick_at,
               PreSail.internal_pick_at,
      PreSail.chooseAt, PreSail.undefined_bitvector_at, get, getThe, MonadStateOf.get, EStateM.get,
          pure,
      EStateM.pure]
    obtain ⟨t, hr, -⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
    rw [hr]
    exact ⟨_, _, rfl⟩
  obtain ⟨r, t, hr⟩ := hA
  have he := userPrefixA_edesr s
  simp only [hr, Kit.Core.ObservationFrame.stateOf, edesrP] at he
  have hzt : t.regs.bank_BitVec_32 Bank_BitVec_32.EDESR = 0#32 := by rw [he]; exact hz
  exact ⟨r, t, by simp [bind, EStateM.bind, hr, PreSail.readReg_apply, readReg, hzt, IsZero, pure,
                        EStateM.pure]⟩

/-! ## Invariant carrying (item 8 readiness, as a named hypothesis) -/

/-- `x` keeps `I` on every result state (normal or error). -/
def Pres {α : Type} (I : State → Prop) (x : SailM α) : Prop :=
  ∀ t, I t → I (Kit.Core.ObservationFrame.stateOf (x t))

theorem pres_iff {α : Type} (I : State → Prop) (x : SailM α) :
    Pres I x ↔ ∀ t, I t → I (Kit.Core.ObservationFrame.stateOf (x t)) := Iff.rfl

theorem pres_bind {α β : Type} {I : State → Prop} {x : SailM α} {f : α → SailM β} (hx : Pres I x)
    (hf : ∀ v, Pres I (f v)) : Pres I (x >>= f) := by
  intro t ht
  have h1 := hx t ht
  show I (Kit.Core.ObservationFrame.stateOf (EStateM.bind x f t))
  unfold EStateM.bind
  revert h1
  rcases x t with ⟨v, u⟩ | ⟨e, u⟩
  · intro h1; exact hf v u h1
  · intro h1; exact h1

/-- A successful action and a caught nonterminal exception retain the instruction phase.
Once Sail has taken an exception, execution resumes only at the cycle epilogue. -/
def CycleOutcomeReady {α : Type} (I E : State → Prop)
    (result : EStateM.Result (Sail.Error exception) State α) : Prop :=
  match result with
  | .error (.User e) t => if IsExceptionTaken e then E t else I t
  | .error _ t | .ok _ t => I t

/-- A returned value carries instruction readiness. -/
theorem cycleOutcomeReady_ok_iff {α : Type} {I E : State → Prop} {v : α} {t : State} :
    CycleOutcomeReady I E (.ok v t) ↔ I t := Iff.rfl

/-- The instruction phase is preserved up to the transition to the cycle epilogue. -/
def PresCycleReady {α : Type} (I E : State → Prop) (x : SailM α) : Prop :=
  ∀ t, I t → CycleOutcomeReady I E (x t)

theorem presCycleReady_ok {α : Type} {I E : State → Prop} {x : SailM α}
    (h : PresCycleReady I E x) {s t : State} {v : α} (ready : I s) (outcome : x s = .ok v t) :
    I t := by
  simpa only [outcome, CycleOutcomeReady] using h s ready

theorem presCycleReady_of_pres {α : Type} {I E : State → Prop} {x : SailM α}
    (h : Pres I x) (endReady : ∀ t, I t → E t) : PresCycleReady I E x := by
  intro s ready
  have kept := h s ready
  rcases result : x s with ⟨v, t⟩ | ⟨e, t⟩
  · simpa only [result, CycleOutcomeReady, Kit.Core.ObservationFrame.stateOf] using kept
  · have it : I t := by
      simpa only [result, Kit.Core.ObservationFrame.stateOf] using kept
    cases e <;> simp only [CycleOutcomeReady]
    all_goals first | exact it | (split <;> first | exact endReady t it | exact it)

theorem cycleOutcomeReady_bind {α β : Type} {P I E : State → Prop}
    {x : SailM α} {f : α → SailM β} {s : State} (entry : ∀ t, P t → I t)
    (h : CycleOutcomeReady P E (x s))
    (hf : ∀ a t, x s = .ok a t → P t → CycleOutcomeReady I E (f a t)) : CycleOutcomeReady I E
        ((x >>= f) s) :=
      by
  show CycleOutcomeReady I E (EStateM.bind x f s)
  unfold EStateM.bind
  cases outcome : x s with
  | ok a t => exact hf a t outcome (by simpa only [outcome, CycleOutcomeReady] using h)
  | error e t =>
    rw [outcome] at h
    cases e <;> simp only [CycleOutcomeReady] at h ⊢
    all_goals first
      | exact entry t h
      | (split <;> rename_i taken <;> simp only [taken, ite_true, ite_false] at h
          <;> first | exact h | exact entry t h)

theorem execHandler_exceptionTaken (enc : __InstrEnc) (w : BitVec 32) (e : exception)
    (t : State) (taken : IsExceptionTaken e = true) : execHandler enc w e t = .ok () t := by
  cases e <;> simp [IsExceptionTaken] at taken
  rfl

private structure CycleInvS (P I E : State → Prop) : Prop where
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
  decK : ∀ (real : Type) [SailReal real] w, PresCycleReady I E
      (__DecodeExecute (real := real) .__A64 w : SailM Unit)
  pmuK : Pres I (PMUEvent PMU_EVENT_INST_RETIRED)
  toEnd : ∀ t, I t → E t
  handlerE : ∀ enc w ex t, I t → E (Kit.Core.ObservationFrame.stateOf (execHandler enc w ex t))
  endQ : ∀ t, E t → NoME userEnd t

/-- **Cycle readiness carried (hypothesis bundle, L1 item 8 "complete per-cycle off-frame
    coverage").** An
invariant `P` before instruction fetch, an execution invariant `I`, and epilogue readiness `E`.
The pre-fetch frames keep `P` and supply fetch scope. A successful fetch supplies `I`, which the
    instruction
frames carry through execution. Taken exceptions enter `E`. The off-frames end without a model
    error. -/
def CycleInv (P I E : State → Prop) : Prop :=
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
  (∀ (real : Type) [SailReal real] w, PresCycleReady I E
   (__DecodeExecute (real := real) .__A64 w : SailM Unit)) ∧
  (Pres I (PMUEvent PMU_EVENT_INST_RETIRED)) ∧
  (∀ t, I t → E t) ∧
  (∀ enc w ex t, I t → E (Kit.Core.ObservationFrame.stateOf (execHandler enc w ex t))) ∧
  (∀ t, E t → NoME userEnd t)

theorem cycleInv_iff (P I E : State → Prop) : CycleInv P I E ↔ (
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
  (∀ (real : Type) [SailReal real] w, PresCycleReady I E
   (__DecodeExecute (real := real) .__A64 w : SailM Unit)) ∧
  (Pres I (PMUEvent PMU_EVENT_INST_RETIRED)) ∧
  (∀ t, I t → E t) ∧
  (∀ enc w ex t, I t → E (Kit.Core.ObservationFrame.stateOf (execHandler enc w ex t))) ∧
  (∀ t, E t → NoME userEnd t)) := Iff.rfl

private theorem CycleInv.toS {P I E : State → Prop} (h : CycleInv P I E) : CycleInvS P I E := by
  obtain ⟨off, user, cycle, btt, entry, draws, noInterrupt, prefixK, fetchAddrK, fetchScope,
          fetchK, midK, midQ, decK, pmuK, toEnd, handlerE, endQ⟩ :=
    h
  exact {
    off := off, user := user, cycle := cycle, btt := btt, entry := entry,
    draws := draws, noInterrupt := noInterrupt, prefixK := prefixK, fetchAddrK := fetchAddrK,
    fetchScope := fetchScope, fetchK := fetchK, midK := midK, midQ := midQ, decK := decK,
    pmuK := pmuK, toEnd := toEnd, handlerE := handlerE, endQ := endQ
  }

/-- Exception entry has no model error (L1 item 6 "exclude internal model error on complete
    exception entry"): the
instruction handler, and the fetch fault path (a fetch in scope whose word view has no word). -/
private structure ExcEntryNoMES (I : State → Prop) : Prop where
  handler : ∀ enc w ex t, I t → NoME (execHandler enc w ex) t
  fetchFault : ∀ t, I t → FetchScope t → fetchWord? t t.regs._PC = none →
    NoME (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t

def ExcEntryNoME (I : State → Prop) : Prop :=
  (∀ enc w ex t, I t → NoME (execHandler enc w ex) t) ∧
  (∀ t, I t → FetchScope t → fetchWord? t t.regs._PC = none → NoME
   (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)

theorem excEntryNoME_iff (I : State → Prop) : ExcEntryNoME I ↔ (
  (∀ enc w ex t, I t → NoME (execHandler enc w ex) t) ∧
  (∀ t, I t → FetchScope t → fetchWord? t t.regs._PC = none → NoME
   (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)) := Iff.rfl

private theorem ExcEntryNoME.toS {I : State → Prop} (h : ExcEntryNoME I) : ExcEntryNoMES I := by
  obtain ⟨handler, fetchFault⟩ := h
  exact { handler := handler, fetchFault := fetchFault }

/-- Interrupt entry has no model error: the pending-interrupt hook (`Exception.interruptHook`
    reduces it to the six
entries). The top-level SError entry is not needed: no step throws an SError (`NoSErrorStep`), so
`__TopLevel`'s
SError handler is never run.
    (P2 restatement, boss-approved: the former `∀ b t, NoME (topHandler (.Error_SError b)) t`
was too strong at an arbitrary state.) -/
def IntEntryNoME (I : State → Prop) : Prop :=
  ∀ req t, I t → NoME (TakePendingInterrupts req) t

theorem intEntryNoME_iff (I : State → Prop) : IntEntryNoME I ↔
    ∀ req t, I t → NoME (TakePendingInterrupts req) t := by
  unfold IntEntryNoME; exact Iff.rfl

theorem cycleDraws_ok (s : State) (hoff : Debug.Off s) : ∃ v t, (cycleDraws : SailM InterruptReq) s
    = .ok v t :=
  by
  obtain ⟨w, hw, -⟩ := hoff.noHalt.edscr
  obtain ⟨t, hr, h1, h2, h3, h4⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  unfold cycleDraws Halted
  simp only [bind, EStateM.bind, undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
             get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure, hr]
  obtain ⟨t', hr', -⟩ := hw t ⟨h1, h2, h3, h4⟩
  split
  · exact ⟨_, _, rfl⟩
  · rename_i heq
    exfalso
    split at heq <;> rename_i hin
    · cases heq
    · split at hin
      · cases hin
      · unfold EStateM.bind at hin; rw [hr'] at hin; cases hin

theorem topHandler_noME (u : exception) (t : State) (hno : ∀ b, u ≠ .Error_SError b) :
    NoME (topHandler u) t := by
  cases u with
  | Error_SError b => exact absurd rfl (hno b)
  | Error_ExceptionTaken _ => exact noME_pure _ _
  | _ => exact noME_throwUser _ _

theorem bind_ok {α β : Type} {x : SailM α} {f : α → SailM β} {t u : State} {v : β}
    (h : (x >>= f) t = .ok v u) : ∃ a t', x t = .ok a t' ∧ f a t' = .ok v u := by
  revert h
  show EStateM.bind x f t = _ → _
  unfold EStateM.bind
  rcases x t with ⟨a, t'⟩ | ⟨e, t'⟩
  · intro h; exact ⟨a, t', rfl, h⟩
  · intro h; cases h

theorem userFetchAddr_val {t u : State} {pc : BitVec 64}
    (h : (userFetchAddr : SailM (BitVec 64)) t = .ok pc u) :
    pc = u.regs._PC := by
  have key : ∀ s : State, (ThisInstrAddr 64 : SailM (BitVec 64)) s = .ok s.regs._PC s := fun s => by
    rw [thisInstrAddr64_ok]; congr 1
    simp [Sail.BitVec.castWidth, Sail.BitVec.extractLsb, Sail.Int.toNatChecked]
    first | (ext i hi; simp [hi]) | (apply BitVec.eq_of_toNat_eq; simp) | rfl
  unfold userFetchAddr at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  rw [key] at h
  injection h with h1 h2
  subst h2; exact h1.symm

theorem tryCatch_ok {α : Type} {x : SailM α} {h : exception → SailM α} {t u : State} {v : α}
    (hr : (sailTryCatch x h : SailM α) t = .ok v u) :
    x t = .ok v u ∨ ∃ ex t', x t = .error (.User ex) t' ∧ h ex t' = .ok v u := by
  revert hr
  show PreSail.sailTryCatch x h t = _ → _
  simp only [PreSail.sailTryCatch, EStateM.tryCatch]
  rcases hx : x t with ⟨v', t'⟩ | ⟨e, t'⟩
  · intro hr; exact Or.inl hr
  · cases e with
    | User ex => intro hr; exact Or.inr ⟨ex, t', rfl, hr⟩
    | _ => intro hr; cases hr

theorem pres_ok {α : Type} {I : State → Prop} {x : SailM α} (hp : Pres I x) {t u : State} {v : α}
    (ht : I t) (h : x t = .ok v u) : I u := by
  have := hp t ht; rwa [h] at this

theorem pres_err {α : Type} {I : State → Prop} {x : SailM α} (hp : Pres I x) {t u : State} {e}
    (ht : I t) (h : x t = .error e u) : I u := by
  have := hp t ht; rwa [h] at this

section
variable {real : Type} [SailReal real]

theorem userBody_noME [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    {P I E : State → Prop} (hR' : CycleInv P I E)
    (hDec : ∀ w t, I t → NoME (__DecodeExecute (real := real) .__A64 w : SailM Unit) t)
    (hExc' : ExcEntryNoME I) (t : State) (pt : P t) : NoME (userBody (real := real)) t := by
  have hR := hR'.toS
  have hExc := hExc'.toS
  unfold userBody
  have it := hR.entry t pt
  obtain ⟨d0, t0, h0⟩ := userPrefix_ok t (hR.off t it) (hR.cycle t it).edesrZero
  refine noME_bind (noME_of_ok h0) fun d t3 h3 => ?_
  have p3 : P t3 := pres_ok hR.prefixK pt h3
  have innerK (s : State) (ps : P s) : CycleOutcomeReady I E ((do
      let pc ← userFetchAddr
      let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
      userMid fetched.1 fetched.2
      (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
      PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) s) := by
    have address := presCycleReady_of_pres hR.fetchAddrK (fun u pu => hR.toEnd u (hR.entry u pu)) s
        ps
    refine cycleOutcomeReady_bind hR.entry address fun pc u addr pu => ?_
    have scope := hR.fetchScope s pc u ps addr
    refine cycleOutcomeReady_bind (fun _ h => h) (hR.fetchK pc u pu) fun fetched v actual iv => ?_
    obtain ⟨enc, opcode⟩ := fetched
    have a64 := scoped_fetch_encoding scope actual
    subst enc
    refine cycleOutcomeReady_bind (fun _ h => h)
      (presCycleReady_of_pres (hR.midK .__A64 opcode) hR.toEnd v iv) fun _ w _ iw => ?_
    exact cycleOutcomeReady_bind (fun _ h => h) (hR.decK real opcode w iw) fun _ z _ iz =>
      presCycleReady_of_pres hR.pmuK hR.toEnd z iz
  refine noME_bind (noME_tryCatch ?_ ?_) fun _ t4 h4 => hR.endQ t4 ?_
  · obtain ⟨pc0, t50, h50⟩ := userFetchAddr_ok t3
    refine noME_bind (noME_of_ok h50) fun pc t5 h5 => ?_
    have p5 : P t5 := pres_ok hR.fetchAddrK p3 h5
    have scope := hR.fetchScope t3 pc t5 p3 h5
    have hpc := userFetchAddr_val h5
    subst hpc
    refine noME_bind ?_ fun f t6 h6 => ?_
    · cases hw : fetchWord? t5 t5.regs._PC with
      | none => exact hExc.fetchFault t5 (hR.entry t5 p5) scope hw
      | some w =>
        obtain ⟨u, -, -, -, hf, -⟩ := fetchProducer t5 scope w hw
        exact noME_of_ok hf
    obtain ⟨enc, opcode⟩ := f
    have a64 := scoped_fetch_encoding scope h6
    subst enc
    have i6 : I t6 := by simpa only [h6, CycleOutcomeReady] using hR.fetchK t5.regs._PC t5 p5
    refine noME_bind (hR.midQ .__A64 opcode t6 i6) fun _ t7 h7 => ?_
    have i7 : I t7 := pres_ok (hR.midK .__A64 opcode) i6 h7
    refine noME_bind (hDec opcode t7 i7) fun _ t8 h8 => ?_
    have i8 : I t8 := presCycleReady_ok (hR.decK real opcode) i7 h8
    obtain ⟨u, hu, -⟩ :=
      Debug.Off.pmu_quiet t8 (hR.off t8 i8) (hR.user t8 i8) PMU_EVENT_INST_RETIRED
    exact noME_of_ok hu
  · intro ex t' he
    have atError := innerK t3 p3
    rw [he] at atError
    by_cases taken : IsExceptionTaken ex = true
    · exact noME_of_ok (execHandler_exceptionTaken d.1 d.2 ex t' taken)
    · exact hExc.handler _ _ ex t' (by simpa only [CycleOutcomeReady,
                                                   ite_eq_right taken] using atError)
  · rcases tryCatch_ok h4 with hb | ⟨ex, t', hb, hh⟩
    · exact hR.toEnd t4 (by simpa only [hb, CycleOutcomeReady] using innerK t3 p3)
    · have atError := innerK t3 p3
      rw [hb] at atError
      by_cases taken : IsExceptionTaken ex = true
      · have same := execHandler_exceptionTaken d.1 d.2 ex t' taken
        rw [same] at hh
        have ht : t' = t4 := (EStateM.Result.ok.inj hh).2
        rw [← ht]
        simpa only [CycleOutcomeReady, ite_eq_left taken] using atError
      · have kept : I t' := by simpa only [CycleOutcomeReady, ite_eq_right taken] using atError
        have ready := hR.handlerE d.1 d.2 ex t' kept
        rwa [hh] at ready

/-- `__TopLevel`'s body under its SError catch (`topLevel_userBody`). -/
def cycleTry (req : InterruptReq) : SailM Unit := do
  let taken ← TakePendingInterrupts req
  if !taken then (do
    let w ← readReg Register.Branchtypetaken
    if BEq.beq w BranchType.BranchType_RESET then (do
      CheckResetCatch ()
      writeReg Register.Branchtypetaken BranchType.BranchType_UNKNOWN)
    else pure ()
    (userBody (real := real) : SailM Unit))
  else pure ()

theorem cycleTry_eq (req : InterruptReq) : cycleTry (real := real) req = (do
    let taken ← TakePendingInterrupts req
    if !taken then (do
      let w ← readReg Register.Branchtypetaken
      if BEq.beq w BranchType.BranchType_RESET then (do
        CheckResetCatch ()
        writeReg Register.Branchtypetaken BranchType.BranchType_UNKNOWN)
      else pure ()
      (userBody (real := real) : SailM Unit))
    else pure ()) := by
  unfold cycleTry; rfl

/-- **Named obligation `noSError` (L1 #6 P2; not proved, owner: pipeline's User-only closure
    generator).** From a
pre-fetch state, after the cycle draws, the body never throws an SError. True because the only
    thrower,
`ThrowSError` inside `TakeUnmaskedPhysicalSErrorInterrupts`, never fires with `PSTATE.nRW = 0`
(`Exception.serror_preserves_of_a64`). -/
def NoSErrorStep (P : State → Prop) : Prop :=
  ∀ s req t1, P s → (cycleDraws : SailM InterruptReq) s = .ok req t1 →
    ∀ b t, cycleTry (real := real) req t1 ≠ .error (.User (.Error_SError b)) t

theorem noSErrorStep_iff (P : State → Prop) : NoSErrorStep (real := real) P ↔
    ∀ s req t1, P s → (cycleDraws : SailM InterruptReq) s = .ok req t1 →
      ∀ b t, cycleTry (real := real) req t1 ≠ .error (.User (.Error_SError b)) t := by
  unfold NoSErrorStep; exact Iff.rfl

/-- **Cycle-wide model-error exclusion (conditional assembly, option (a)).** From a state of the
    cycle invariant, one
`__TopLevel` step ends normally or with an architectural exception, never in a model-internal error,
    given:
`hR` the cycle readiness carried across the frames (L1 item 8), `hDec` per-form decode-execute
    without model error
(L1 item 1), `hExc` exception entry without model error (L1 item 6), `hInt` interrupt entry without
    model error
(the pending-interrupt hook `Exception.interruptHook` and the six entries). -/
theorem cycle_noModelError [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    {P I E : State → Prop} (hR' : CycleInv P I E)
    (hDec : ∀ w t, I t → NoME (__DecodeExecute (real := real) .__A64 w : SailM Unit) t)
    (hExc : ExcEntryNoME I) (hInt : IntEntryNoME I) (hSE : NoSErrorStep (real := real) P)
        (s : State) (hs : P s) :
    NoME (__TopLevel (real := real) () : SailM Unit) s := by
  have hR := hR'.toS
  have hoff := hR.off s (hR.entry s hs)
  unfold NoME
  rw [topLevel_userBody cycleSplit userStep s hoff]
  show NoME _ s
  obtain ⟨r0, t0, h0⟩ := cycleDraws_ok s hoff
  refine noME_bind (noME_of_ok h0) fun req t1 h1 => ?_
  have i1 := hR.draws s req t1 hs h1
  refine noME_tryCatch ?_ fun u t hu => topHandler_noME u t fun b hb => by
    subst hb; exact (noSErrorStep_iff P).1 hSE s req t1 hs h1 b t (by rw [cycleTry_eq]; exact hu)
  refine noME_bind (hInt req t1 (hR.entry t1 i1)) fun taken t2 h2 => ?_
  cases taken
  · have i2 := hR.noInterrupt req t1 t2 i1 h2
    have hb : (BEq.beq (Register.Branchtypetaken.get t2.regs) BranchType.BranchType_RESET) = false
        :=
      by
      have h := hR.btt t2 (hR.entry t2 i2)
      unfold BttNotReset at h
      revert h
      show ¬Register.Branchtypetaken.get t2.regs = _ → _
      cases Register.Branchtypetaken.get t2.regs <;> intro h <;> first | rfl | exact absurd rfl h
    refine noME_bind (noME_of_ok (u := t2) (v := t2.regs.Branchtypetaken) rfl) fun w t3 h3 => ?_
    injection h3 with hw ht
    subst hw ht
    rw [show (Register.Branchtypetaken.get t2.regs == BranchType.BranchType_RESET) = false from hb]
    simp only [Bool.false_eq_true, ite_false]
    exact userBody_noME hR' hDec hExc t2 i2
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    exact noME_pure _ _

end

end IsaWitness.Std.UserView
