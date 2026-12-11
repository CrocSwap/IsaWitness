/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.CacheWalkControls
public import IsaWitness.Std.UserView.Decode.Forms.Internal.CacheTranslateAddress
public import IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkQueries
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkPost
import all IsaWitness.Std.UserView.Decode.Forms.Internal.CacheTranslateAddress
import all IsaWitness.Std.Kit.Tools.NoUser
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkQueries
public import IsaWitness.Std.UserView.Decode.Forms.Internal.CacheMaintenanceQueries
import all IsaWitness.Std.UserView.Decode.Forms.Internal.CacheMaintenanceQueries
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.UserView.Decode.SystemPhase IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.Translate.Proof
namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option Elab.async false
def CacheAction {α : Type} (base : State) (a : SailM α) : Prop :=
  ∀ s, walkSnapshot s = walkSnapshot base →
    DecoderOutcome a s ∧ ∀ v t, a s = .ok v t → walkSnapshot t = walkSnapshot s

theorem cacheBind {α β : Type} (base : State) (a : SailM α) (next : α → SailM β)
    (first : CacheAction base a) (rest : ∀ v, CacheAction base (next v)) :
    CacheAction base (EStateM.bind a next) := by
  intro s same
  obtain ⟨out, kept⟩ := first s same
  refine ⟨decoderOutcome_bind a next s out
    (fun v t actual _ => (rest v t ((kept v t actual).trans same)).1), ?_⟩
  intro b u actual
  cases ha : a s with
  | error e t => simp only [EStateM.bind, ha] at actual; cases actual
  | ok v t =>
    have fr := kept v t ha
    have h : next v t = .ok b u := by simpa only [EStateM.bind, ha] using actual
    exact ((rest v t (fr.trans same)).2 b u h).trans fr

theorem cacheIte {α : Type} {base : State} {c : Prop} [Decidable c] {p q : SailM α}
    (hp : CacheAction base p) (hq : CacheAction base q) : CacheAction base (if c then p else q) := by
  split <;> assumption

theorem cacheSame {α : Type} (base : State) (a : SailM α) (phase : CycleExecReady base)
    (framed : ∀ s, CycleExecReady s → FramedAction s a) : CacheAction base a := by
  intro s same
  obtain ⟨out, kept⟩ := framed s (execReady_of_snapshot phase same) s rfl
  exact ⟨out, fun v t h => congrArg (Footprint.restore walkWrites default) (kept v t h)⟩

open IsaWitness.Std.Mem IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
theorem dcDescriptor_run (c : CacheRecord) (s : State) (phase : CycleExecReady s) :
    Runs (CreateAccDescDC c) s (fun acc t => t.regs = s.regs ∧
      acc.acctype = .AccessType_DC ∧ acc.el = EL0 ∧ acc.ss = .SS_NonSecure ∧ acc.ls64 = false) := by
  obtain ⟨step, secure⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨noRme, el3, ns⟩ := secure
  have user := step.user
  let t1 := bumpState 769 s
  let t2 := skipState (security0Sites s.regs) t1
  let t3 := skipState (mpamGPR0Sites s.regs) t2
  have frame2 : t2.regs = s.regs := (skipState_regs _ _).trans (bump_regs _ _)
  have frame3 : t3.regs = s.regs := (skipState_regs _ _).trans frame2
  have sameMPAM : GenMPAMcurEL .AccessType_DC t2 = GenMPAMcurEL .AccessType_GPR t2 := rfl
  let seed := {newAccDescGPR0 (adDraw s) s.regs with acctype := AccessType.AccessType_DC}
  have init : NewAccDesc .AccessType_DC s = .ok seed t3 := by
    unfold NewAccDesc
    simp only [bind_assoc]
    refine (bind_okS (occLabel_run 769 s)).trans ?_
    refine (bind_okS (adDraw_eq s)).trans ?_
    refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := t1) rfl).trans ?_
    refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := t1) rfl).trans ?_
    refine (bind_okS (securityStateAtEL_run' _ user.el0 t1 user.noAArch32Above user.securityEncoding)).trans ?_
    refine (bind_okS (sameMPAM.trans (genMpamCur_run _ t2 frame2 user.el0 user.noAArch32Above
      user.aa64el0 user.securityEncoding user.aarch64))).trans ?_
    rfl
  let out := {seed with cacheop := c.cacheop, cachetype := c.cachetype, opscope := c.opscope}
  refine ⟨out, t3, ?_, frame3, rfl, user.el0, ?_, rfl⟩
  · unfold CreateAccDescDC
    exact (bind_okS init).trans rfl
  · change security0 s.regs = .SS_NonSecure
    simp [security0, noRme, el3]
    exact ns



def CachePost {α : Type} (base : State) (a : SailM α) (p : α → Prop) : Prop :=
  ∀ s, walkSnapshot s = walkSnapshot base → DecoderOutcome a s ∧
    ∀ v t, a s = .ok v t → walkSnapshot t = walkSnapshot s ∧ p v

theorem cachePostBind {α β : Type} (base : State) (a : SailM α) (k : α → SailM β) (p : α → Prop)
    (first : CachePost base a p) (next : ∀ v, p v → CacheAction base (k v)) :
    CacheAction base (EStateM.bind a k) := by
  intro s same
  obtain ⟨out, kept⟩ := first s same
  refine ⟨decoderOutcome_bind a k s out (fun v t h _ =>
    (next v (kept v t h).2 t ((kept v t h).1.trans same)).1), ?_⟩
  intro b u actual
  cases h : a s with
  | error e t => simp only [EStateM.bind, h] at actual; cases actual
  | ok v t =>
    have fr := kept v t h
    have later : k v t = .ok b u := by simpa only [EStateM.bind, h] using actual
    exact ((next v fr.2 t (fr.1.trans same)).2 b u later).trans fr.1

def dcAccess (a : AccessDescriptor) : Prop :=
    a.acctype = .AccessType_DC ∧ a.el = EL0 ∧ a.ss = .SS_NonSecure ∧ a.ls64 = false

theorem cacheDesc (base : State) (phase : CycleExecReady base) (c : CacheRecord) :
    CachePost base (CreateAccDescDC c) dcAccess := by
  intro s same
  have ph := execReady_of_snapshot phase same
  obtain ⟨a, t, actual, reg, props⟩ := dcDescriptor_run c s ph
  refine ⟨cycleDecodeOutcome_of_ok actual (Decode.cycleExecReady_sameRegs reg ph), ?_⟩
  intro b u eq
  rw [actual] at eq
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj eq
  exact ⟨congrArg (Footprint.restore walkWrites default) reg, props⟩

def FaultSafe (ad : AddressDescriptor) : Prop :=
  IsFault ad = true → TranslationFaultShape ad.fault ∧ (ad.fault.access.acctype == .AccessType_IFETCH) = false

def DcWalkFaults (base : State) : Prop :=
  ∀ va acc, dcAccess acc → ∀ s, walkSnapshot s = walkSnapshot base → ∀ ad t,
    AArch64_FullTranslate va acc true s = .ok ad t → FaultSafe ad

private theorem cvacTranslated (base : State) (phase : CycleExecReady base) (faults : DcWalkFaults base)
    (va : BitVec 64) (acc : AccessDescriptor) (key : dcAccess acc) :
    CachePost base (AArch64_TranslateAddress va acc true 0) FaultSafe := by
  intro s same
  have ph := execReady_of_snapshot phase same
  have nv : (acc.acctype == .AccessType_NV2) = false := by rw [key.1]; rfl
  have noFetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [key.1]; rfl
  have ⟨out, fr⟩ := translateAddress_outcome va acc true 0 s ph nv noFetch
  refine ⟨out, ?_⟩
  intro ad t h
  have passed := (translateSteady va acc true 0 s ph nv noFetch
    (fun f => TranslationFaultShape f ∧ (f.access.acctype == .AccessType_IFETCH) = false)
    (fun u sameU => faults va acc key u (sameU.trans same))).2
  exact ⟨by simpa only [h, stateOf] using fr, by simpa only [FaultSafe, h] using passed⟩

private theorem cvacAbort (base : State) (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs)
    (cfg : MatchesChipFull gb10 base.regs) (va : BitVec 64) (ad : AddressDescriptor) (ok : FaultSafe ad)
    (fault : IsFault ad = true) : CacheAction base (AArch64_Abort va ad.fault) := by
  intro s same
  obtain ⟨t, actual, epilogue⟩ := gb10_dataAbort_outcome va ad.fault s (execReady_of_snapshot phase same)
    (ok fault).1 (ok fault).2 (cacheWalk_latch same latch) (cacheWalk_matches gb10 same cfg)
  refine ⟨cycleDecodeOutcome_of_taken actual epilogue, ?_⟩
  intro v u h
  rw [actual] at h
  cases h

private theorem cacheQuery {α : Type} (base : State) (phase : CycleExecReady base) (a : SailM α)
    (frame : IsaWitness.Std.Kit.Core.ObservationFrame.Preserves SystemPhase.regsOf a)
    (clean : IsaWitness.Std.Kit.Tools.NoUser.NoUser a) : CacheAction base a := by
  intro s same
  have regs : (stateOf (a s)).regs = s.regs := frame s
  have retained :=  Decode.cycleExecReady_sameRegs regs (execReady_of_snapshot phase same)
  refine ⟨⟨fun _ t h => clean s _ t h, ?_, ?_⟩, ?_⟩
  · cases h : a s with
    | ok => trivial
    | error e t => cases e <;> first | trivial | exact (clean s _ t h).elim
  · cases h : a s with
    | ok v t => exact cycleOutcomeReady_ok_iff.2 (by simpa only [h, stateOf] using retained)
    | error e t =>
      have r : CycleExecReady t := by simpa only [h, stateOf] using retained
      cases e <;> first | exact r | exact (clean s _ t h).elim
  · intro v t h
    rw [h] at regs
    exact congrArg (Footprint.restore walkWrites default) regs


local macro "dc_steps" base:ident ph:ident latch:ident cfg:ident faults:ident : tactic =>
  `(tactic| repeat' first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | with_reducible_and_instances refine cachePostBind $base (CreateAccDescDC _) _ dcAccess (cacheDesc $base $ph _) (fun _ ha => ?_)
        | with_reducible_and_instances refine cachePostBind $base (AArch64_TranslateAddress _ _ true 0) _ FaultSafe (cvacTranslated $base $ph $faults _ _ (by assumption)) (fun _ hf => ?_)
        | refine cacheBind $base _ _ ?_ (fun _ => ?_))
    | (ev_head occLabel; exact cacheSame $base _ $ph (fun s h => framedQuery s _ h (fun t => ⟨_, _, occLabel_run _ t, rfl⟩)))
    | (ev_head ASID_read; apply cacheQuery $base $ph _ <;> first | apply CacheWalk.CacheOps.asidRegs | apply CacheWalk.CacheOps.asidNoUser)
    | (ev_head VMID_read; apply cacheQuery $base $ph _ <;> first | apply CacheWalk.CacheOps.vmidRegs | apply CacheWalk.CacheOps.vmidNoUser)
    | (ev_head HaveSecureState; apply cacheQuery $base $ph _ <;> first | apply CacheWalk.CacheOps.secureRegs | apply CacheWalk.CacheOps.secureNoUser)
    | (ev_head IsInHost; apply cacheQuery $base $ph _ <;> first | apply CacheWalk.CacheOps.hostRegs | apply CacheWalk.CacheOps.hostNoUser)
    | (ev_head DCInstNeedsTranslation; apply cacheQuery $base $ph _ <;> first | apply CacheWalk.CacheOps.needsRegs | apply CacheWalk.CacheOps.needsNoUser)
    | (ev_head __UNKNOWN_FullAddress; apply cacheQuery $base $ph _ <;> first | apply CacheWalk.CacheOps.fullAddressRegs | apply CacheWalk.CacheOps.fullAddressNoUser)
    | (ev_head __UNKNOWN_Shareability; apply cacheQuery $base $ph _ <;> first | apply CacheWalk.CacheOps.shareRegs | apply CacheWalk.CacheOps.shareNoUser)
    | (ev_head undefined_CacheRecord; apply cacheQuery $base $ph _ <;> first | apply CacheWalk.CacheOps.recordRegs | apply CacheWalk.CacheOps.recordNoUser)
    | (ev_head undefined_SecurityState; apply cacheQuery $base $ph _ <;> first | apply CacheWalk.CacheOps.securityRegs | apply CacheWalk.CacheOps.securityNoUser)
    | (ev_head CACHE_OP; apply cacheQuery $base $ph _ <;> first | apply CacheWalk.CacheOps.cacheRegs | apply CacheWalk.CacheOps.cacheNoUser)
    | (ev_head AArch64_Abort; exact cvacAbort $base $ph $latch $cfg _ _ (by assumption) (by assumption))
    | (ev_head ite; split)
    | (ev_head Pure.pure; exact cacheSame $base _ $ph (fun s h => framedPure s _ h))
    | (ev_head ArmFull.readReg; exact cacheSame $base _ $ph (fun s h => framedRead s _ h))
    | (ev_head EL2Enabled; exact cacheSame $base _ $ph (fun s h => framedEL2Enabled s h))
    | (ev_head IsFeatureImplemented; exact cacheSame $base _ $ph (fun s h => framedFeature s _ h)))

private theorem scopePoDPFallback : __IMPDEF_boolean "Memory system does not supports PoDP" = (pure false : SailM Bool) := by
  unfold __IMPDEF_boolean ImpDefBool
  rfl

private theorem scopePoPFallback : __IMPDEF_boolean "Memory system does not supports PoP" = (pure false : SailM Bool) := by
  unfold __IMPDEF_boolean ImpDefBool
  rfl

theorem dcByVa (base : State) (va : BitVec 64) (kind : CacheType) (op : CacheOp) (scope : CacheOpScope)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (cfg : MatchesChipFull gb10 base.regs)
    (faults : DcWalkFaults base) (byVa : (scope == .CacheOpScope_SetWay) = false)
    (notPoE : (scope == .CacheOpScope_PoE) = false) (notPoPA : (scope == .CacheOpScope_PoPA) = false)
    (notInv : (op == .CacheOp_Invalidate) = false) :
    CacheAction base (AArch64_DC va kind op scope) := by
  unfold AArch64_DC
  simp only [byVa, notPoE, notPoPA, notInv, scopePoDPFallback, scopePoPFallback, ite_self, pure_bind,
    Bool.false_eq_true, ↓reduceIte]
  dc_steps base phase latch cfg faults
end IsaWitness.Chip.GB10.CacheMaintenance
end
