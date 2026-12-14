/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Core.P.Model.Closure.RL
import IsaWitness.ModelIface.Step.Kit.EvKnownI
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProfilingRead

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.ModelIface.Step.S3ReadyRegs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

variable [IsaWitness.ModelIface.Step.StepFacts]

def queryInputs (s : State) := (s.regs, s.choiceState, s.choiceOcc)

def queryResult {α : Type} (r : EStateM.Result (Sail.Error exception) State α) :=
  match r with
  | .ok a s => (Except.ok a, queryInputs s)
  | .error e s => (Except.error e, queryInputs s)

def RegisterQuery {α : Type} (x : SailM α) : Prop :=
  ∀ s t, queryInputs s = queryInputs t → queryResult (x s) = queryResult (x t)

private theorem query_bind {α β : Type} (x : SailM α) (f : α → SailM β) (hx : RegisterQuery x)
    (hf : ∀ a, RegisterQuery (f a)) : RegisterQuery (x >>= f) := by
  intro s t h
  have h1 := hx s t h
  change queryResult (EStateM.bind x f s) = queryResult (EStateM.bind x f t)
  cases lhs : x s <;> cases rhs : x t <;>
    simp only [lhs, rhs, EStateM.bind, queryResult, Prod.mk.injEq, Except.ok.injEq,
      Except.error.injEq] at h1 ⊢
  · obtain ⟨rfl, next⟩ := h1; exact hf _ _ _ next
  · cases h1.1
  · cases h1.1
  · exact h1

private theorem query_try {α : Type} (x : SailM α) (f : Sail.Error exception → SailM α)
    (hx : RegisterQuery x) (hf : ∀ e, RegisterQuery (f e)) :
    RegisterQuery (EStateM.tryCatch x f) := by
  intro s t h
  have h1 := hx s t h
  cases lhs : x s <;> cases rhs : x t <;>
    simp only [lhs, rhs, EStateM.tryCatch, queryResult, Prod.mk.injEq, Except.ok.injEq,
      Except.error.injEq] at h1 ⊢
  · exact h1
  · cases h1.1
  · cases h1.1
  · obtain ⟨rfl, next⟩ := h1; exact hf _ _ _ next

private theorem queryClosed : ClosedRL (fun r1 r2 => r1 = r2) @RegisterQuery where
  pure := fun _ _ _ h => congrArg (fun x => (Except.ok _, x)) h
  bind := fun _ _ hx hf => query_bind _ _ hx hf
  throw := fun _ _ _ h => congrArg (fun x => (Except.error _, x)) h
  readReg := fun reg _ s t h =>
    congrArg (fun x => (Except.ok (reg.get x.1), x)) h
  logEvent := fun _ _ _ h => congrArg (fun x => (Except.ok (), x)) h
  occLabel := fun site s t h => by
    have hr : s.regs = t.regs := congrArg Prod.fst h
    have hcs : s.choiceState = t.choiceState := congrArg (fun x => x.2.1) h
    have ho : s.choiceOcc = t.choiceOcc := congrArg (fun x => x.2.2) h
    change queryResult (PreSail.occLabel site s) = queryResult (PreSail.occLabel site t)
    rw [occLabel_run, occLabel_run]
    simp only [queryResult, queryInputs, nextLabel, bumpState, hr, hcs, ho]
  chooseAt := fun kind l s t h => by
    have hr : s.regs = t.regs := congrArg Prod.fst h
    have hcs : s.choiceState = t.choiceState := congrArg (fun x => x.2.1) h
    have ho : s.choiceOcc = t.choiceOcc := congrArg (fun x => x.2.2) h
    simp only [PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      bind, EStateM.bind, pure, EStateM.pure, queryResult, queryInputs, hr, hcs, ho]
  choose := fun kind s t h => by
    have hr : s.regs = t.regs := congrArg Prod.fst h
    have hcs : s.choiceState = t.choiceState := congrArg (fun x => x.2.1) h
    have ho : s.choiceOcc = t.choiceOcc := congrArg (fun x => x.2.2) h
    simp only [PreSail.choose, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      queryResult, queryInputs, hr, hcs, ho]
  writeByte := fun _ _ _ _ h => congrArg (fun x => (Except.ok _, x)) h
  tryCatch := query_try

macro "s3_query_tac" : tactic =>
  `(tactic| repeat' (first
    | rl_heads queryClosed resolving (intros; subst_vars; rfl)
    | ev_known_i IsaWitness.ModelIface.Step.S3ReadyRegs.QueryAuto
    | rl_prims queryClosed resolving (intros; subst_vars; rfl)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

theorem QueryAuto.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    RegisterQuery (IsFeatureImplemented f) := by
  intro s t h; have hr : s.regs = t.regs := congrArg Prod.fst h
  rw [feature_run, feature_run, hr]; exact congrArg (fun x => (Except.ok _, x)) h

theorem QueryAuto.ArmFull.Functions.HaveEL (el : BitVec 2) : RegisterQuery (HaveEL el) := by
  intro s t h; have hr : s.regs = t.regs := congrArg Prod.fst h
  rw [IsaWitness.Std.Regime.haveEL_run, IsaWitness.Std.Regime.haveEL_run, hr]
  exact congrArg (fun x => (Except.ok _, x)) h

theorem QueryAuto.ArmFull.Functions.HaveVirtHostExt (u : Unit) :
    RegisterQuery (HaveVirtHostExt u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveVirtHostExt; s3_query_tac

theorem QueryAuto.ArmFull.Functions.HaveRME (u : Unit) : RegisterQuery (HaveRME u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveRME; s3_query_tac

theorem QueryAuto.ArmFull.Functions.HaveSecureEL2Ext (u : Unit) :
    RegisterQuery (HaveSecureEL2Ext u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveSecureEL2Ext; s3_query_tac

theorem QueryAuto.ArmFull.Functions.HaveBRBEv1p1 (u : Unit) :
    RegisterQuery (HaveBRBEv1p1 u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveBRBEv1p1; s3_query_tac

theorem QueryAuto.ArmFull.Functions.HaveStatisticalProfiling (u : Unit) :
    RegisterQuery (HaveStatisticalProfiling u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveStatisticalProfiling; s3_query_tac

theorem QueryAuto.ArmFull.Functions.HaveAArch32 (u : Unit) : RegisterQuery (HaveAArch32 u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveAArch32; s3_query_tac

theorem QueryAuto.ArmFull.Functions.HaveAArch64 (u : Unit) : RegisterQuery (HaveAArch64 u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveAArch64; s3_query_tac

theorem QueryAuto.ArmFull.Functions.SecureOnlyImplementation (u : Unit) :
    RegisterQuery (SecureOnlyImplementation u) := by
  cases u; intro s t h
  change queryResult (__IMPDEF_boolean "Secure-only implementation" s) =
    queryResult (__IMPDEF_boolean "Secure-only implementation" t)
  unfold __IMPDEF_boolean
  rw [IsaWitness.Std.Regime.secureOnly_run, IsaWitness.Std.Regime.secureOnly_run]
  exact congrArg (fun x => (Except.ok _, x)) h

theorem QueryAuto.ArmFull.Functions.HaveSecureState (u : Unit) :
    RegisterQuery (HaveSecureState u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveSecureState; s3_query_tac

theorem QueryAuto.ArmFull.Functions.EffectiveSCR_EL3_NS (u : Unit) :
    RegisterQuery (EffectiveSCR_EL3_NS u) := by
  cases u; unfold _root_.ArmFull.Functions.EffectiveSCR_EL3_NS; s3_query_tac

theorem QueryAuto.ArmFull.Functions.Unreachable (u : Unit) : RegisterQuery (Unreachable u) := by
  cases u; unfold _root_.ArmFull.Functions.Unreachable; s3_query_tac

theorem QueryAuto.ArmFull.Functions.IsSecureEL2Enabled (u : Unit) :
    RegisterQuery (IsSecureEL2Enabled u) := by
  cases u; unfold _root_.ArmFull.Functions.IsSecureEL2Enabled; s3_query_tac

theorem QueryAuto.ArmFull.Functions.EL2Enabled (u : Unit) : RegisterQuery (EL2Enabled u) := by
  cases u; unfold _root_.ArmFull.Functions.EL2Enabled; s3_query_tac

theorem QueryAuto.ArmFull.Functions.ELIsInHost (el : BitVec 2) :
    RegisterQuery (ELIsInHost el) := by
  unfold _root_.ArmFull.Functions.ELIsInHost; s3_query_tac

theorem QueryAuto.ArmFull.Functions.IsInHost (u : Unit) : RegisterQuery (IsInHost u) := by
  cases u; unfold _root_.ArmFull.Functions.IsInHost; s3_query_tac

theorem QueryAuto.ArmFull.Functions.ELUsingAArch32 (el : BitVec 2) :
    RegisterQuery (ELUsingAArch32 el) := by
  unfold _root_.ArmFull.Functions.ELUsingAArch32; s3_query_tac

theorem QueryAuto.ArmFull.Functions.UsingAArch32 (u : Unit) : RegisterQuery (UsingAArch32 u) := by
  cases u; unfold _root_.ArmFull.Functions.UsingAArch32; s3_query_tac

theorem QueryAuto.ArmFull.Functions.SecurityStateAtEL (el : BitVec 2) :
    RegisterQuery (SecurityStateAtEL el) := by
  unfold _root_.ArmFull.Functions.SecurityStateAtEL; s3_query_tac

theorem QueryAuto.ArmFull.Functions.CurrentSecurityState (u : Unit) :
    RegisterQuery (CurrentSecurityState u) := by
  cases u; unfold _root_.ArmFull.Functions.CurrentSecurityState; s3_query_tac

theorem QueryAuto.ArmFull.Functions.C27bSelect (allowed : BitVec 256) :
    RegisterQuery (C27bSelect allowed) := by
  unfold _root_.ArmFull.Functions.C27bSelect; s3_query_tac

private theorem reservedSimpleAllowedQuery_s3 (i : Int) :
    RegisterQuery (C27bSimpleAllowed .Unpredictable_RESERVEDNSxB i) := by
  change RegisterQuery (if i != 4 then if i != 5 then
    (do pure ((← HaveSecureEL2Ext ()) || (i ≥b 2))) else pure false else pure false)
  s3_query_tac

private theorem reservedConstrainQuery_s3 (width : Nat) :
    RegisterQuery (ConstrainUnpredictableBits .Unpredictable_RESERVEDNSxB width) := by
  unfold ConstrainUnpredictableBits
  repeat'
    first
    | (ev_head C27bSimpleAllowed; exact reservedSimpleAllowedQuery_s3 _)
    | rl_heads queryClosed resolving (intros; subst_vars; rfl)
    | ev_known_i IsaWitness.ModelIface.Step.S3ReadyRegs.QueryAuto
    | rl_prims queryClosed resolving (intros; subst_vars; rfl)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem QueryAuto.ArmFull.Functions.ProfilingBufferOwner (u : Unit) :
    RegisterQuery (ProfilingBufferOwner u) := by
  cases u
  unfold _root_.ArmFull.Functions.ProfilingBufferOwner
  repeat'
    first
    | (ev_head ConstrainUnpredictableBits; exact reservedConstrainQuery_s3 _)
    | rl_heads queryClosed resolving (intros; subst_vars; rfl)
    | ev_known_i IsaWitness.ModelIface.Step.S3ReadyRegs.QueryAuto
    | rl_prims queryClosed resolving (intros; subst_vars; rfl)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem QueryAuto.ArmFull.Functions.ProfilingBufferEnabled (u : Unit) :
    RegisterQuery (ProfilingBufferEnabled u) := by
  cases u; unfold _root_.ArmFull.Functions.ProfilingBufferEnabled; s3_query_tac

theorem QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled__1 (el : BitVec 2) :
    RegisterQuery (StatisticalProfilingEnabled__1 el) := by
  unfold _root_.ArmFull.Functions.StatisticalProfilingEnabled__1; s3_query_tac

theorem statisticalProfilingQuery_s3 : RegisterQuery (StatisticalProfilingEnabled ()) := by
  unfold _root_.ArmFull.Functions.StatisticalProfilingEnabled; s3_query_tac

theorem branchRecordAllowedQuery_s3 (el : BitVec 2) :
    RegisterQuery (BranchRecordAllowed el) := by
  unfold _root_.ArmFull.Functions.BranchRecordAllowed; s3_query_tac

source_projection_frame br_keep_s3 :
  fun (el : BitVec 2) => BranchRecordAllowed el using IsaWitness.Std.Exception.rmte

private theorem answers_same_regs {α : Type} {p : SailM α} {s t : State} {v : α}
    (query : RegisterQuery p) (frame : Preserves IsaWitness.Std.Exception.rmte p)
    (regs : t.regs = s.regs) (h : Debug.Answers p s v) : Debug.Answers p t v := by
  intro u same
  let initial : State := { u with mem := s.mem, tags := s.tags, events := s.events }
  have agrees : Drive.Same s initial := ⟨same.1.trans regs, rfl, rfl, rfl⟩
  obtain ⟨w, first, _⟩ := h initial agrees
  have outcome := query initial u rfl
  rw [first] at outcome
  cases actual : p u with
  | error e failed =>
    simp only [actual, queryResult, Prod.mk.injEq] at outcome; cases outcome.1
  | ok a finish =>
    simp only [actual, queryResult, Prod.mk.injEq, Except.ok.injEq] at outcome
    have sameFinish := success_projection IsaWitness.Std.Exception.rmte p frame u finish a actual
    have preserved : Drive.Same u finish := by
      simpa only [Drive.Same, IsaWitness.Std.Exception.rmte, Prod.mk.injEq] using sameFinish
    exact ⟨finish, outcome.1.symm ▸ actual, preserved⟩

theorem cycleExecReady_sameRegs_pf {s t : State} (regs : t.regs = s.regs)
    (phase : CycleExecReady s) : CycleExecReady t := by
  have h := phase.1
  have hEdscr : ∃ w, Debug.Answers (EDSCR_read ()) t w ∧ _get_EDSCR_Type_HDE w = 0#1 ∧
      _get_EDSCR_Type_TDA w = 0#1 ∧
      (_get_EDSCR_Type_STATUS w = 1#6 ∨ _get_EDSCR_Type_STATUS w = 2#6) := by
    obtain ⟨w, hans, h1, h2, h3⟩ := h.off.noHalt.edscr
    refine ⟨w, fun t' hsame => ?_, h1, h2, h3⟩
    obtain ⟨u, hu, _⟩ := hans s ⟨rfl, rfl, rfl, rfl⟩
    have hreg : t'.regs = s.regs := hsame.1.trans regs
    have hu' : BitVec.updateSubrange (Register._EDSCR.get s.regs) 30 29
        (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2) = w := by
      unfold EDSCR_read at hu
      exact (by simpa only [bind, EStateM.bind, pure, EStateM.pure, readReg, PreSail.readReg,
        get, getThe, MonadStateOf.get, EStateM.get, EStateM.Result.ok.injEq] using hu : _ ∧ _).1
    refine ⟨t', ?_, rfl, rfl, rfl, rfl⟩
    unfold EDSCR_read
    simp only [bind, EStateM.bind, pure, EStateM.pure, readReg, PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, hreg, hu']
  have hEdeccr : Debug.Answers (EDECCR_read ()) t 0#32 := by
    intro t' hsame
    obtain ⟨u, hu, _⟩ := h.off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
    have hreg : t'.regs = s.regs := hsame.1.trans regs
    have hu' : BitVec.updateSubrange (Register._EDECCR.get s.regs) 31 0
        (BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32) = 0#32 := by
      unfold EDECCR_read at hu
      exact (by simpa only [bind, EStateM.bind, pure, EStateM.pure, readReg, PreSail.readReg,
        get, getThe, MonadStateOf.get, EStateM.get, EStateM.Result.ok.injEq] using hu : _ ∧ _).1
    refine ⟨t', ?_, rfl, rfl, rfl, rfl⟩
    unfold EDECCR_read
    simp only [bind, EStateM.bind, pure, EStateM.pure, readReg, PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, hreg, hu']
  have hSpe : Debug.Answers (StatisticalProfilingEnabled ()) t false :=
    answers_same_regs statisticalProfilingQuery_s3
      (IsaWitness.Std.UserView.CycleReads.sp_keep ()) regs h.off.speOff
  have hBrbe : Debug.Answers (BranchRecordAllowed t.regs.PSTATE.EL) t false := by
    rw [regs]
    exact answers_same_regs (branchRecordAllowedQuery_s3 _) (br_keep_s3 _) regs h.off.brbeOff
  refine ⟨⟨⟨regs.symm ▸ h.off.mdscr, ⟨hEdscr, hEdeccr, regs.symm ▸ h.off.noHalt.edecr⟩,
    hSpe, regs.symm ▸ h.off.speIdle, hBrbe⟩,
    ⟨regs.symm ▸ h.user.el0, regs.symm ▸ h.user.aarch64, regs.symm ▸ h.user.noAArch32Above,
      regs.symm ▸ h.user.securityEncoding, regs.symm ▸ h.user.aa64el0,
      regs.symm ▸ h.user.pmuCounters⟩,
    regs.symm ▸ h.cycle, regs.symm ▸ h.btt⟩, regs.symm ▸ phase.2⟩

end IsaWitness.ModelIface.Step.S3ReadyRegs
