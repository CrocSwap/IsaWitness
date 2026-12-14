/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Spsr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Vo
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Obs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Only
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg5Eq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Spsr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Trace
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Vo
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Choice.Internal.DeadDraw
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
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.UndefEntry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.UndefEntry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySecurityState
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryProfileOwner
public import IsaWitness.ModelIface.Step.Cycle.Internal.ThisInstrA64
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Cycle.Internal.ThisInstrA64

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! The routed SVC and undefined-instruction callers reach architectural exception entry. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
open ArmFull.Register

namespace IsaWitness.Std.UserView

set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

def supervisorCallRoute {α : Type}
    (onEntry : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM α)
        (immediate_in : (BitVec 16)) : SailM α := do
  let immediate : (BitVec 16) := immediate_in
  let w__0 ← (( do (UsingAArch32 ()) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      (AArch32_ITAdvance ()))
  else (pure (()))
  (SSAdvance ())
  let route_to_el2 ← (( do
    if ((← do
         if ((← do
              let w__1 ← (( do readReg Register.PSTATE ) : SailM ProcState )
              (pure (((w__1.EL == EL0) : Bool)))) : Bool)
         then
           (do
             (EL2Enabled ()))
         else (pure false)) : Bool)
    then
      (do
        let w__4 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
        (pure ((((_get_HCR_EL2_Type_TGE w__4) == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  let preferred_exception_return ← (( do (NextInstrAddr 64) ) : SailM (BitVec 64) )
  let vect_offset : Int := (BitVec.toNat 0x0#4)
  let except ← (( do (ExceptionSyndrome .Exception_SupervisorCall) ) : SailM ExceptionRecord )
  let except : ExceptionRecord :=
    { except with syndrome := (Sail.BitVec.updateSubrange except.syndrome 15 0 immediate) }
  let w__5 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  if (((BitVec.toNat w__5.EL) >b (BitVec.toNat EL1)) : Bool)
  then
    (do
      let w__6 ← (( do readReg Register.PSTATE ) : SailM ProcState )
      (onEntry w__6.EL except preferred_exception_return vect_offset))
  else
    (do
      if (route_to_el2 : Bool)
      then
        (do
          (onEntry EL2 except preferred_exception_return vect_offset))
      else
        (do
          (onEntry EL1 except preferred_exception_return vect_offset)))


abbrev EntryContinuation := BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit

def undefinedFaultRoute (onEntry : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit)
    (_ : Unit) : SailM Unit :=
  do
  let route_to_el2 ← (( do
    if ((← do
         if ((← do
              let w__0 ← (( do readReg PSTATE ) : SailM ProcState )
              (pure (((w__0.EL == EL0) : Bool)))) : Bool)
         then
           (do
             (EL2Enabled ()))
         else (pure false)) : Bool)
    then
      (do
        let w__3 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
        (pure ((((_get_HCR_EL2_Type_TGE w__3) == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  let preferred_exception_return ← (( do (ThisInstrAddr 64) ) : SailM (BitVec 64) )
  let vect_offset : Int := (BitVec.toNat 0x0#4)
  let except ← (( do (ExceptionSyndrome .Exception_Uncategorized) ) : SailM ExceptionRecord )
  let w__4 ← (( do readReg PSTATE ) : SailM ProcState )
  if (((BitVec.toNat w__4.EL) >b (BitVec.toNat EL1)) : Bool)
  then
    (do
      let w__5 ← (( do readReg PSTATE ) : SailM ProcState )
      (onEntry w__5.EL except preferred_exception_return vect_offset))
  else
    (do
      if (route_to_el2 : Bool)
      then
        (do
          (onEntry EL2 except preferred_exception_return vect_offset))
      else
        (do
          (onEntry EL1 except preferred_exception_return vect_offset)))

theorem supervisorCallRoute_agrees :
    supervisorCallRoute AArch64_TakeException = AArch64_CallSupervisor := by
  unfold supervisorCallRoute AArch64_CallSupervisor
  rfl

theorem undefinedFaultRoute_agrees :
    undefinedFaultRoute AArch64_TakeException = AArch64_UndefinedFault := by
  unfold undefinedFaultRoute AArch64_UndefinedFault
  rfl

def noSS (r : Regs) : Regs :=
  { r with PSTATE := { r.PSTATE with SS := 0#1 } }

theorem el2Enabled_preserves_regs :
    IsaWitness.Std.Kit.Core.ObservationFrame.Preserves
      (fun s : State => s.regs) (EL2Enabled ()) := by
  intro s
  rw [IsaWitness.Std.Regime.el2Enabled_run]
  exact IsaWitness.Std.Regime.el2Enabled_regs s

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Shim.IsaWitness.Std.Exception.Iesb.currentSecurity_regs,\
    IsaWitness.Shim.IsaWitness.Std.Exception.Iesb.elUsingAArch32_regs,\
    IsaWitness.Std.UserView.el2Enabled_preserves_regs"
        in
source_projection_frame debugTarget_regs : DebugTarget () using (fun s : State => s.regs)

private theorem ssAdvance_keeps {s out : State} (h : SSAdvance () s = .ok () out) :
    noSS out.regs = noSS s.regs := by
  unfold SSAdvance at h
  obtain ⟨target, u, ht, h⟩ := Exception.bind_ok h
  have ut := debugTarget_regs s
  rw [ht] at ut
  change u.regs = s.regs at ut
  obtain ⟨step, v, hv, h⟩ := Exception.bind_ok h
  have vu : v.regs = u.regs := by
    obtain ⟨mode, w, hm, hv⟩ := Exception.bind_ok hv
    have wu := Iesb.elUsingAArch32_regs target u
    rw [hm] at wu
    change w.regs = u.regs at wu
    cases mode
    · have r : readReg Register.MDSCR_EL1 w = .ok (Register.MDSCR_EL1.get w.regs) w := rfl
      simp only [Bool.not_false, ite_true, bind, EStateM.bind, r, pure_apply,
                 EStateM.Result.ok.injEq] at hv
      exact (congrArg SequentialState.regs hv.2).symm.trans wu
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind, EStateM.bind, pure_apply,
                 EStateM.Result.ok.injEq] at hv
      exact (congrArg SequentialState.regs hv.2).symm.trans wu
  obtain ⟨active, w, hw, h⟩ := Exception.bind_ok h
  have wv : w.regs = v.regs := by
    cases step
    · simp only [Bool.false_eq_true, ite_false, pure_apply, EStateM.Result.ok.injEq] at hw
      exact (congrArg SequentialState.regs hw.2).symm
    · have r : readReg Register.PSTATE v = .ok v.regs.PSTATE v := rfl
      simp only [Bool.true_eq, ite_true, bind, EStateM.bind, r, pure_apply,
                 EStateM.Result.ok.injEq] at hw
      exact (congrArg SequentialState.regs hw.2).symm
  have ws := wv.trans (vu.trans ut)
  cases active
  · simp only [Bool.false_eq_true, ite_false, pure_apply, EStateM.Result.ok.injEq] at h
    rw [← h.2, ws]
  · have read : readReg Register.PSTATE w = .ok w.regs.PSTATE w := rfl
    simp only [Bool.true_eq, ite_true, bind, EStateM.bind, read, PreSail.writeReg_apply,
      EStateM.Result.ok.injEq] at h
    rw [← h.2, ← ws]
    rfl


private theorem excSyndrome_fields (k : Exception) (s : State) :
    ∃ rec t, ExceptionSyndrome k s = .ok rec t ∧ t.regs = s.regs ∧
      rec.exceptype = k ∧ rec.pavalid = false :=
  ⟨_, _, rfl, rfl, rfl, rfl⟩

private theorem entryConfig_sameWithoutSingleStep {s t : State}
    (cfg : EntryLivenessConfig s.regs) (same : noSS t.regs = noSS s.regs) :
    EntryLivenessConfig t.regs := by
  have features := congrArg Regs.FeatureImpl same
  change t.regs.FeatureImpl = s.regs.FeatureImpl at features
  obtain ⟨aa64, noAa32El0, noAa32Above, noSme, noRme, noPfar, noBrbe, noGcs, vectorLengths⟩ := cfg
  refine EntryLivenessConfig.intro ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [featureAt, features] using aa64
  · simpa only [featureAt, features] using noAa32El0
  · simpa only [noAArch32Above, featureAt, features] using noAa32Above
  · simpa only [featureAt, features] using noSme
  · simpa only [featureAt, features] using noRme
  · simpa only [featureAt, features] using noPfar
  · simpa only [featureAt, features] using noBrbe
  · simpa only [featureAt, features] using noGcs
  · have key (r : Regs) : ImplementationParametersWellFormed (noSS r) =
      ImplementationParametersWellFormed r :=
    rfl
    rw [← key, same, key]
    exact vectorLengths

def CutFacts (src : State) (kind : Exception) (r : ExceptionRecord) (t : State) : Prop :=
  noSS t.regs = noSS src.regs ∧ r.exceptype = kind ∧ r.pavalid = false

noncomputable def checkCut (p : ExceptionRecord → State → Prop) : EntryContinuation :=
  fun _ r _ _ t => @ite _ (p r t) (Classical.propDecidable _) (.ok () t) (.error .Exit t)

theorem checkedCut (caller : EntryContinuation → SailM Unit) (s entry : State)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (routed : ∀ next : EntryContinuation, caller next s = next el rec ret off entry)
    (p : ExceptionRecord → State → Prop)
    (ok : ∃ t, caller (checkCut p) s = .ok () t) : p rec entry := by
  classical
  obtain ⟨t, ht⟩ := ok
  have e := routed (checkCut p)
  rw [ht] at e
  by_cases h : p rec entry
  · exact h
  · simp [checkCut, h] at e

theorem checkCut_of_facts {s t : State} {kind : Exception} {rec : ExceptionRecord}
    (h : CutFacts s kind rec t) (el : BitVec 2) (ret : BitVec 64) (off : Int) :
    checkCut (CutFacts s kind) el rec ret off t = .ok () t := by
  classical
  simp [checkCut, h]

private theorem svcChecked (imm : BitVec 16) (s entry : State) (el : BitVec 2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (f : Form)
    (ready : UserReady f s) (enc : UserView.StepInt.ThisInstrA64 s.regs)
    (routed : ∀ next : EntryContinuation, supervisorCallRoute next imm s = next el rec ret off
     entry) :
    ∃ out, supervisorCallRoute (checkCut (CutFacts s .Exception_SupervisorCall)) imm s = .ok () out
        :=
      by
  have hMode : UsingAArch32 () s = .ok false s :=
    usingAArch32_false s ready.aarch64 (by simp [ready.aa64el0])
  cases hStep : SSAdvance () s with
  | error e u =>
    have impossible := routed (fun _ _ _ _ => pure ())
    simp [supervisorCallRoute, bind, EStateM.bind, hMode, hStep, pure_apply] at impossible
  | ok x u =>
    cases x
    have hu := ssAdvance_keeps hStep
    have uEL : u.regs.PSTATE.EL = EL0 :=
      (show u.regs.PSTATE.EL = s.regs.PSTATE.EL from congrArg (fun r => r.PSTATE.EL) hu).trans
          ready.el0
    have encSame := congrArg (fun r => r.«__ThisInstrEnc») hu
    change u.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» at encSame
    have uInstr : u.regs.«__ThisInstrEnc» ≠ .__T16 := encSame ▸ enc.not_t16
    let v := (el2Enabled u).2
    have hEL2 : EL2Enabled () u = .ok (el2Enabled u).1 v := el2Enabled_run u
    have vRegs : v.regs = u.regs := el2Enabled_regs u
    obtain ⟨w, hW, wRegs, _, _, _⟩ := nextInstrAddr_keeps v (vRegs ▸ uInstr)
    obtain ⟨rec, t, ht, tRegs, hKind, hPa⟩ := excSyndrome_fields .Exception_SupervisorCall w
    let updated := { rec with syndrome := Sail.BitVec.updateSubrange rec.syndrome 15 0 imm }
    have key : noSS t.regs = noSS s.regs :=
      (congrArg noSS (tRegs.trans (wRegs.trans vRegs))).trans hu
    have facts : CutFacts s .Exception_SupervisorCall updated t := ⟨key, hKind, hPa⟩
    have check (el : BitVec 2) : checkCut (CutFacts s .Exception_SupervisorCall) el updated
        (v.regs._PC + 4) 0 t = .ok () t := checkCut_of_facts facts _ _ _
    have uw : t.regs.PSTATE.EL = EL0 := by rw [tRegs, wRegs, vRegs, uEL]
    have ua : readReg Register.PSTATE u = .ok u.regs.PSTATE u := rfl
    have ta : readReg Register.PSTATE t = .ok t.regs.PSTATE t := rfl
    have hBelow : (t.regs.PSTATE.EL.toNat >b EL1.toNat) = false := by rw [uw]; rfl
    have hH : readReg Register.HCR_EL2 v = .ok (Register.HCR_EL2.get v.regs) v := rfl
    have rewrite (el : BitVec 2) :
        checkCut (CutFacts s .Exception_SupervisorCall) el
          { rec with syndrome := Sail.BitVec.updateSubrange rec.syndrome 15 0 imm }
          (v.regs._PC + 4) 0 t = .ok () t := check el
    have zero : Int.ofNat (0#4).toNat = 0 := rfl
    refine ⟨t, ?_⟩
    cases is2 : (el2Enabled u).1
    · simp only [supervisorCallRoute, bind, EStateM.bind, hMode, Bool.false_eq_true, ite_false,
                 pure_apply, hStep,
        ua, uEL, beq_self_eq_true, ite_true, hEL2, is2, hW, ht, ta, hBelow, zero, rewrite]
      exact check EL1
    · by_cases tge : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get v.regs) == 1#1) = true <;>
        simp only [supervisorCallRoute, bind, EStateM.bind, hMode, Bool.false_eq_true, ite_false,
                   pure_apply, hStep,
          ua, uEL, beq_self_eq_true, ite_true, hEL2, is2, hH, hW, ht, ta, hBelow, tge]
      · exact check EL2
      · exact check EL1

private theorem undefChecked (s : State) (el0 : s.regs.PSTATE.EL = EL0) :
    ∃ out, undefinedFaultRoute (checkCut (CutFacts s .Exception_Uncategorized)) () s = .ok () out :=
      by
  let u := (el2Enabled s).2
  have hEL2 : EL2Enabled () s = .ok (el2Enabled s).1 u := el2Enabled_run s
  have ur : u.regs = s.regs := el2Enabled_regs s
  have hPC := thisInstrAddr_run u
  obtain ⟨rec, t, ht, tr, hKind, hPa⟩ := excSyndrome_fields .Exception_Uncategorized u
  have hBelow : (t.regs.PSTATE.EL.toNat >b EL1.toNat) = false := by rw [tr, ur, el0]; rfl
  have facts : CutFacts s .Exception_Uncategorized rec t :=
    ⟨congrArg noSS (tr.trans ur), hKind, hPa⟩
  have read : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  have tread : readReg Register.PSTATE t = .ok t.regs.PSTATE t := rfl
  have hH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get u.regs) u := rfl
  have check (el : BitVec 2) :
      checkCut (CutFacts s .Exception_Uncategorized) el rec u.regs._PC 0 t = .ok () t :=
    checkCut_of_facts facts _ _ _
  have zero : Int.ofNat (0#4).toNat = 0 := rfl
  refine ⟨t, ?_⟩
  cases is2 : (el2Enabled s).1
  · simp only [undefinedFaultRoute, bind, EStateM.bind, read, el0, beq_self_eq_true, ite_true,
               hEL2, is2,
      Bool.false_eq_true, ite_false, pure_apply, hPC, ht, tread, hBelow, zero, check]
    exact check EL1
  · by_cases tge : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 1#1) = true <;>
      simp only [undefinedFaultRoute, bind, EStateM.bind, read, el0, beq_self_eq_true, ite_true,
                 hEL2, is2,
        Bool.false_eq_true, ite_false, pure_apply, hH, hPC, ht, tread, hBelow, tge]
    · exact check EL2
    · exact check EL1


theorem take_at_known_cut (f : Form) (s entry : State) (kind : Exception)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (ready : UserReady f s) (configuration : EntryLivenessConfig s.regs)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry)
    (facts : CutFacts s kind rec entry) (hk : EntryLivenessKind kind)
    (enc : EntryReportReadsLength kind → s.regs.«__ThisInstrEnc» ≠ .__T16) :
    ∃ t, AArch64_TakeException el rec ret off entry = .error (.User (.Error_ExceptionTaken ())) t :=
      by
  obtain ⟨same, actualKind, pa⟩ := facts
  have sameEl : entry.regs.PSTATE.EL = s.regs.PSTATE.EL :=
    congrArg (fun r => r.PSTATE.EL) same
  have sameInstr : entry.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» :=
    congrArg (fun r => r.«__ThisInstrEnc») same
  have hRecord : EntryLivenessRecord entry.regs rec := by
    apply EntryLivenessRecord.intro (actualKind ▸ hk) _ pa
    intro reads
    rw [sameInstr]
    exact enc (actualKind ▸ reads)
  exact takeException_el0_taken el rec ret off entry ctx quiet
    (sameEl.trans ready.el0) (entryConfig_sameWithoutSingleStep configuration same) hRecord

theorem supervisorCallRoute_taken (f : Form) (imm : BitVec 16) (s entry : State)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (ready : UserReady f s) (configuration : EntryLivenessConfig s.regs)
    (enc : UserView.StepInt.ThisInstrA64 s.regs)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      supervisorCallRoute next imm s = next el rec ret off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) t := by
  have facts := checkedCut (fun k => supervisorCallRoute k imm) s entry el rec ret off routed _
    (svcChecked imm s entry el rec ret off f ready enc routed)
  obtain ⟨t, ht⟩ := take_at_known_cut f s entry .Exception_SupervisorCall el rec ret off
    ready configuration ctx quiet facts ((entryLivenessKind_iff _).mpr (.inl (.inl rfl)))
    (fun _ => UserView.StepInt.ThisInstrA64.not_t16 enc)
  exact ⟨t, by rw [← supervisorCallRoute_agrees, routed, ht]⟩

theorem undefinedFaultRoute_taken (f : Form) (s entry : State)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (ready : UserReady f s) (configuration : EntryLivenessConfig s.regs)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      undefinedFaultRoute next () s = next el rec ret off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, AArch64_UndefinedFault () s = .error (.User (.Error_ExceptionTaken ())) t := by
  have facts := checkedCut (fun k => undefinedFaultRoute k ()) s entry el rec ret off routed _
    (undefChecked s ready.el0)
  obtain ⟨t, ht⟩ := take_at_known_cut f s entry .Exception_Uncategorized el rec ret off
    ready configuration ctx quiet facts ((entryLivenessKind_iff _).mpr (.inl (.inr (.inl rfl)))) (by
      intro h
      simp [entryReportReadsLength_iff] at h)
  exact ⟨t, by rw [← undefinedFaultRoute_agrees, routed, ht]⟩

end IsaWitness.Std.UserView

