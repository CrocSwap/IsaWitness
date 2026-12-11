/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheMaintenancePhase
import all IsaWitness.Chip.GB10.CacheMaintenancePhase
import all IsaWitness.Std.UserView.Decode.Forms.Internal.CacheTranslateAddress
import all IsaWitness.Std.UserView.Decode.Forms.Internal.CacheMaintenanceQueries
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.Decode.SystemPhase IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Exception
open IsaWitness.Std.Translate.Proof
open IsaWitness.Chip.GB10 IsaWitness.Chip.GB10.CacheMaintenance
namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option Elab.async false

/-- A returned FullTranslate result supplies the exact fields consumed by data-abort entry. -/
def ReturnedCacheFaults (base : State) : Prop :=
  ∀ va acc aligned,
    (acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC ∨ acc.acctype = .AccessType_DCZero) →
    acc.el = EL0 → acc.ss = .SS_NonSecure → acc.ls64 = false →
    ∀ t, walkSnapshot t = walkSnapshot base → ∀ ad u,
      AArch64_FullTranslate va acc aligned t = .ok ad u → FaultSafe ad

theorem ReturnedCacheFaults.dc {base : State} (faults : ReturnedCacheFaults base) : DcWalkFaults base := by
  intro va acc dc
  exact faults va acc true (.inl dc.1) dc.2.1 dc.2.2.1 dc.2.2.2

theorem translateCache (base : State) (phase : CycleExecReady base) (faults : ReturnedCacheFaults base)
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    (acctype : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC ∨ acc.acctype = .AccessType_DCZero)
    (el : acc.el = EL0) (security : acc.ss = .SS_NonSecure) (ls64 : acc.ls64 = false) :
    CachePost base (AArch64_TranslateAddress va acc aligned size) FaultSafe := by
  intro s same
  have nv : (acc.acctype == .AccessType_NV2) = false := by
    rcases acctype with ty | ty | ty <;> rw [ty] <;> rfl
  have noFetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases acctype with ty | ty | ty <;> rw [ty] <;> rfl
  obtain ⟨out, frame⟩ := translateAddress_outcome va acc aligned size s (execReady_of_snapshot phase same) nv noFetch
  refine ⟨out, ?_⟩
  intro ad t actual
  have returned := (translateSteady va acc aligned size s (execReady_of_snapshot phase same) nv noFetch
    (fun f => TranslationFaultShape f ∧ (f.access.acctype == .AccessType_IFETCH) = false)
    (fun u eq => faults va acc aligned acctype el security ls64 u (eq.trans same))).2
  exact ⟨by simpa only [actual, stateOf] using frame, by simpa only [FaultSafe, actual] using returned⟩

open IsaWitness.Std.Mem IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
private theorem icDescriptor_run (c : CacheRecord) (s : State) (phase : CycleExecReady s) :
    Runs (CreateAccDescIC c) s (fun acc t => t.regs = s.regs ∧
      acc.acctype = .AccessType_IC ∧ acc.el = EL0 ∧ acc.ss = .SS_NonSecure ∧ acc.ls64 = false) := by
  obtain ⟨step, secure⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨noRme, el3, ns⟩ := secure
  have user := step.user
  let t1 := bumpState 769 s
  let t2 := skipState (security0Sites s.regs) t1
  let t3 := skipState (mpamIFetch0Sites s.regs) t2
  have frame2 : t2.regs = s.regs := (skipState_regs _ _).trans (bump_regs _ _)
  have frame3 : t3.regs = s.regs := (skipState_regs _ _).trans frame2
  have sameMPAM : GenMPAMcurEL .AccessType_IC t2 = GenMPAMcurEL .AccessType_IFETCH t2 := rfl
  have mpam : GenMPAMcurEL .AccessType_IFETCH t2 = .ok (mpamIFetch0 s.regs) t3 := by
    unfold GenMPAMcurEL
    refine (bind_okS (x := readReg Register.PSTATE) (a := t2.regs.PSTATE) (s' := t2) rfl).trans ?_
    have atEL : t2.regs.PSTATE.EL = EL0 := frame2.symm ▸ user.el0
    change GenMPAMatEL .AccessType_IFETCH t2.regs.PSTATE.EL t2 = _
    rw [atEL]
    exact genMpamIFetch_run _ user.noAArch32Above user.aa64el0 t2 frame2 user.securityEncoding user.aarch64
  let seed := {newAccDescGPR0 (adDraw s) s.regs with
    acctype := AccessType.AccessType_IC
    mpam := mpamIFetch0 s.regs}
  have init : NewAccDesc .AccessType_IC s = .ok seed t3 := by
    unfold NewAccDesc
    simp only [bind_assoc]
    refine (bind_okS (occLabel_run 769 s)).trans ?_
    refine (bind_okS (adDraw_eq s)).trans ?_
    refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := t1) rfl).trans ?_
    refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := t1) rfl).trans ?_
    refine (bind_okS (securityStateAtEL_run' _ user.el0 t1 user.noAArch32Above user.securityEncoding)).trans ?_
    refine (bind_okS (sameMPAM.trans mpam)).trans ?_
    rfl
  let out := {seed with cacheop := c.cacheop, cachetype := c.cachetype, opscope := c.opscope}
  refine ⟨out, t3, ?_, frame3, rfl, user.el0, ?_, rfl⟩
  · unfold CreateAccDescIC
    exact (bind_okS init).trans rfl
  · change security0 s.regs = .SS_NonSecure
    simp [security0, noRme, el3]
    exact ns

private def icAccess (a : AccessDescriptor) : Prop :=
  a.acctype = .AccessType_IC ∧ a.el = EL0 ∧ a.ss = .SS_NonSecure ∧ a.ls64 = false

private theorem icDesc (base : State) (phase : CycleExecReady base) (c : CacheRecord) :
    CachePost base (CreateAccDescIC c) icAccess := by
  intro s same
  have ph := execReady_of_snapshot phase same
  obtain ⟨a, t, actual, reg, props⟩ := icDescriptor_run c s ph
  refine ⟨cycleDecodeOutcome_of_ok actual (Decode.cycleExecReady_sameRegs reg ph), ?_⟩
  intro b u eq
  rw [actual] at eq
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj eq
  exact ⟨congrArg (Footprint.restore walkWrites default) reg, props⟩


private theorem runLift (a : SailM Unit) :
    SailME.run (liftM a : SailME Unit Unit) = a := by
  funext s
  cases result : a s <;>
    simp only [SailME.run, PreSail.PreSailME.run, liftM, monadLift, MonadLift.monadLift,
      ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map, Bind.bind, ExceptT.run,
      EStateM.bind, pure, EStateM.pure, result]

private theorem liftPure {α : Type} (a : α) :
    (liftM (pure a : SailM α) : SailME Unit α) = pure a := rfl

private theorem liftBind {α β : Type} (a : SailM α) (k : α → SailM β) :
    (liftM (do let v ← a; k v : SailM β) : SailME Unit β) =
      (do let v ← (liftM a : SailME Unit α); (liftM (k v) : SailME Unit β)) := by
  funext s
  cases result : a s <;>
    simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
      Bind.bind, ExceptT.bind, ExceptT.bindCont, EStateM.bind, result]
  all_goals rfl

private theorem liftIte {α : Type} {p : Prop} [Decidable p] (a b : SailM α) :
    (liftM (if p then a else b) : SailME Unit α) =
      (if p then (liftM a : SailME Unit α) else liftM b) := by
  split <;> rfl

private theorem icNeeds : ICInstNeedsTranslation .CacheOpScope_PoU = (pure true : SailM Bool) := by
  unfold ICInstNeedsTranslation __IMPDEF_boolean ImpDefBool
  rfl

theorem icByVa (base : State) (va : BitVec 64) (phase : CycleExecReady base)
    (latch : ThisInstrA64 base.regs) (cfg : MatchesChipFull gb10 base.regs)
    (faults : ReturnedCacheFaults base) :
    CacheAction base (AArch64_IC__1 va .CacheOpScope_PoU) := by
  have translate (acc : AccessDescriptor) (access : icAccess acc) :
      CachePost base (AArch64_TranslateAddress va acc true 0) FaultSafe :=
    translateCache base phase faults va acc true 0 (.inr (.inl access.1)) access.2.1 access.2.2.1 access.2.2.2
  unfold AArch64_IC__1
  simp only [show (CacheOpScope.CacheOpScope_PoU == .CacheOpScope_ALLU) = false from rfl,
    show (CacheOpScope.CacheOpScope_PoU == .CacheOpScope_ALLUIS) = false from rfl, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, Bool.not_true, icNeeds, liftPure, pure_bind]
  simp only [← liftPure, ← liftIte, ← liftBind, runLift]
  change CacheAction base (Bind.bind _ _)
  repeat' first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | refine cachePostBind base (CreateAccDescIC _) _ icAccess (icDesc base phase _) (fun _ ha => ?_)
        | refine cachePostBind base (AArch64_TranslateAddress _ _ true 0) _ FaultSafe (translate _ (by assumption)) (fun _ hf => ?_)
        | refine cacheBind base _ _ ?_ (fun _ => ?_))
    | (ev_head ite; split)
    | (ev_head occLabel; exact cacheSame base _ phase (fun s h => framedQuery s _ h (fun t => ⟨_, _, occLabel_run _ t, rfl⟩)))
    | (ev_head ArmFull.assert; exact cacheSame base _ phase (fun s h => framedAssert s _ _ h))
    | (ev_head ASID_read; apply cacheQuery base phase _ <;> first | apply CacheWalk.CacheOps.asidRegs | apply CacheWalk.CacheOps.asidNoUser)
    | (ev_head VMID_read; apply cacheQuery base phase _ <;> first | apply CacheWalk.CacheOps.vmidRegs | apply CacheWalk.CacheOps.vmidNoUser)
    | (ev_head IsInHost; apply cacheQuery base phase _ <;> first | apply CacheWalk.CacheOps.hostRegs | apply CacheWalk.CacheOps.hostNoUser)
    | (ev_head undefined_CacheRecord; apply cacheQuery base phase _ <;> first | apply CacheWalk.CacheOps.recordRegs | apply CacheWalk.CacheOps.recordNoUser)
    | (ev_head undefined_SecurityState; apply cacheQuery base phase _ <;> first | apply CacheWalk.CacheOps.securityRegs | apply CacheWalk.CacheOps.securityNoUser)
    | (ev_head CACHE_OP; apply cacheQuery base phase _ <;> first | apply CacheWalk.CacheOps.cacheRegs | apply CacheWalk.CacheOps.cacheNoUser)
    | (ev_head AArch64_Abort; exact cvacAbort base phase latch cfg _ _ (by assumption) (by assumption))
    | (ev_head Pure.pure; exact cacheSame base _ phase (fun s h => framedPure s _ h))
    | (ev_head ArmFull.readReg; exact cacheSame base _ phase (fun s h => framedRead s _ h))
    | (ev_head EL2Enabled; exact cacheSame base _ phase (fun s h => framedEL2Enabled s h))

end IsaWitness.Chip.GB10.CacheMaintenance
end
