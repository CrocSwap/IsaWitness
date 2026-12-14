/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProfilingRead
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Step.CycleReadsDefs

public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! The debug and profiling queries that establish cycle readiness read only registers
and Sail choices. Their stable answers therefore survive a translated fetch's memory
or event updates. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Exception.Drive (Same)
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace IsaWitness.Std.UserView.CycleReads

theorem registerQuery_iff {α : Type} (x : SailM α) : RegisterQuery x ↔
    ∀ s t, queryInputs s = queryInputs t → queryResult (x s) = queryResult (x t) := by
  unfold RegisterQuery
  rfl

theorem query_bind {α β : Type} (x : SailM α) (f : α → SailM β) (hx : RegisterQuery x)
    (hf : ∀ a, RegisterQuery (f a)) : RegisterQuery (x >>= f) := by
  refine (registerQuery_iff _).2 fun s t h => ?_
  have h1 := (registerQuery_iff _).1 hx s t h
  change queryResult (EStateM.bind x f s) = queryResult (EStateM.bind x f t)
  cases lhs : x s <;> cases rhs : x t <;>
    simp only [lhs, rhs, EStateM.bind, queryResult, Prod.mk.injEq, Except.ok.injEq,
      Except.error.injEq] at h1 ⊢
  · obtain ⟨rfl, next⟩ := h1
    exact (registerQuery_iff _).1 (hf _) _ _ next
  · cases h1.1
  · cases h1.1
  · exact h1

theorem query_try {α : Type} (x : SailM α) (f : Sail.Error exception → SailM α) (hx : RegisterQuery
  x)
    (hf : ∀ e, RegisterQuery (f e)) : RegisterQuery (EStateM.tryCatch x f) := by
  refine (registerQuery_iff _).2 fun s t h => ?_
  have h1 := (registerQuery_iff _).1 hx s t h
  cases lhs : x s <;> cases rhs : x t <;>
    simp only [lhs, rhs, EStateM.tryCatch, queryResult, Prod.mk.injEq, Except.ok.injEq,
      Except.error.injEq] at h1 ⊢
  · exact h1
  · cases h1.1
  · cases h1.1
  · obtain ⟨rfl, next⟩ := h1
    exact (registerQuery_iff _).1 (hf _) _ _ next

theorem queryClosed : ClosedRL Eq @RegisterQuery where
  pure := fun _ => (registerQuery_iff _).2 fun _ _ h => congrArg (fun x => (Except.ok _, x)) h
  bind := query_bind
  throw := fun _ => (registerQuery_iff _).2 fun _ _ h => congrArg (fun x => (Except.error _, x)) h
  readReg := by
    intro α r _
    refine (registerQuery_iff _).2 fun s t h => ?_
    have eqR : s.regs = t.regs := congrArg Prod.fst h
    simp only [PreSail.readReg_apply, queryResult, h, eqR]
  logEvent := fun _ => (registerQuery_iff _).2 fun _ _ h => congrArg (fun x => (Except.ok _, x)) h
  occLabel := by
    intro n
    refine (registerQuery_iff _).2 fun s t h => ?_
    have eqR : s.regs = t.regs := congrArg Prod.fst h
    have ord := congrArg (fun x => x.2.2) h
    have cs := congrArg (fun x => x.2.1) h
    simp only [occLabel, PreSail.occLabel, bind, EStateM.bind,
      MonadStateOf.modifyGet, modifyGet, EStateM.modifyGet, queryResult, queryInputs] at *
    rw [eqR, ord, cs]
  chooseAt := by
    intro q l
    refine (registerQuery_iff _).2 fun s t h => ?_
    have cs := congrArg (fun x => x.2.1) h
    simp only [PreSail.chooseAt, bind, EStateM.bind, Pure.pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, queryResult, h]
    rw [show s.choiceState = t.choiceState from cs]
  choose := by
    intro q
    refine (registerQuery_iff _).2 fun s t h => ?_
    have regs := congrArg Prod.fst h
    have ord := congrArg (fun x => x.2.2) h
    have cs := congrArg (fun x => x.2.1) h
    unfold PreSail.choose
    simp only [modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, queryInputs, queryResult] at *
    rw [regs, ord, cs]
  writeByte := fun _ _ => (registerQuery_iff _).2 fun _ _ h => congrArg (fun x => (Except.ok _, x))
    h
  tryCatch := query_try

macro "query_tac" : tactic =>
  `(tactic| repeat' (first
    | rl_heads queryClosed resolving (intros; subst_vars; rfl)
    | ev_known_inst IsaWitness.Std.UserView.CycleReads.QueryAuto
    | rl_prims queryClosed resolving (intros; subst_vars; rfl)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

#prop_gen ArmFull.Functions.StatisticalProfilingEnabled RegisterQuery
  IsaWitness.Std.UserView.CycleReads.QueryAuto by
  query_tac
#prop_gen ArmFull.Functions.BranchRecordAllowed RegisterQuery
  IsaWitness.Std.UserView.CycleReads.QueryAuto by
  query_tac

source_projection_frame br_keep : fun (el : BitVec 2) => BranchRecordAllowed el using
  IsaWitness.Std.Exception.rmte

theorem answers_same_regs {α : Type} {p : SailM α} {s t : State} {v : α}
    (query : RegisterQuery p) (frame : Preserves IsaWitness.Std.Exception.rmte p)
    (regs : t.regs = s.regs) (h : Debug.Answers p s v) : Debug.Answers p t v := by
  intro u same
  let initial : State := {u with mem := s.mem, tags := s.tags, events := s.events}
  have agrees : Same s initial := ⟨same.1.trans regs, rfl, rfl, rfl⟩
  obtain ⟨w, first, _⟩ := h initial agrees
  have outcome := (registerQuery_iff _).1 query initial u rfl
  rw [first] at outcome
  cases actual : p u with
  | error e failed => simp only [actual, queryResult, Prod.mk.injEq] at outcome; cases outcome.1
  | ok a finish =>
    simp only [actual, queryResult, Prod.mk.injEq, Except.ok.injEq] at outcome
    have sameFinish := success_projection IsaWitness.Std.Exception.rmte p frame u finish a actual
    have preserved : Same u finish := by
      simpa only [Same, IsaWitness.Std.Exception.rmte, Prod.mk.injEq] using sameFinish
    exact ⟨finish, outcome.1.symm ▸ actual, preserved⟩

/-- Memory, tag and event changes preserve readiness when the register file is unchanged. -/
theorem stepReady_same_regs {s t : State} (regs : t.regs = s.regs)
    (h : UserView.StepReady s) : UserView.StepReady t := by
  obtain ⟨word, readWord, hde, tda, status⟩ := h.off.noHalt.edscr
  obtain ⟨u, before, _⟩ := readWord s ⟨rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.Std.Exception.edscr_read_run] at before
  have decoded := (EStateM.Result.ok.inj before).1
  have readWordT : Debug.Answers (EDSCR_read ()) t word := by
    rw [← decoded, ← regs]
    exact Debug.edscr_answers _
  refine ⟨⟨?_, ⟨⟨word, readWordT, hde, tda, status⟩, ?_, ?_⟩, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [regs] using h.off.mdscr
  · have origin : Same s s := ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨u, raw, _⟩ := Debug.edeccr_answers s s origin
    obtain ⟨v, zero, _⟩ := h.off.noHalt.edeccr s origin
    have sameValue := (EStateM.Result.ok.inj (raw.symm.trans zero)).1
    rw [← sameValue, ← regs]
    exact Debug.edeccr_answers _
  · simpa only [regs] using h.off.noHalt.edecr
  · exact answers_same_regs
      (IsaWitness.Std.UserView.CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled _)
      (sp_keep ()) regs h.off.speOff
  · simpa only [regs] using h.off.speIdle
  · rw [regs]
    exact answers_same_regs
      (IsaWitness.Std.UserView.CycleReads.QueryAuto.ArmFull.Functions.BranchRecordAllowed _)
        (br_keep _) regs h.off.brbeOff
  · simpa only [regs] using h.user.el0
  · simpa only [regs] using h.user.aarch64
  · simpa only [regs] using h.user.noAArch32Above
  · simpa only [regs] using h.user.securityEncoding
  · simpa only [regs] using h.user.aa64el0
  · simpa only [regs] using h.user.pmuCounters
  · simpa only [regs] using h.cycle
  · simpa only [regs] using h.btt

end IsaWitness.Std.UserView.CycleReads
end
