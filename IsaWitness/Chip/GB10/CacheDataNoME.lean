/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheInstructionNoME
import all IsaWitness.Chip.GB10.CacheInstructionNoME
import all IsaWitness.Chip.GB10.CacheMaintenancePhase
import all IsaWitness.Chip.GB10.SysCacheQueryNoME
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
open Lean Elab
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Mem IsaWitness.Std.Exception

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000
set_option Elab.async false

private theorem backedDCDescriptor (c : CacheRecord) (s : State) (phase : CycleExecReady s) :
    Runs (CreateAccDescDC c) s (fun acc t => Frame s t ∧
      acc.acctype = .AccessType_DC ∧ acc.el = EL0 ∧ acc.ss = .SS_NonSecure ∧ acc.ls64 = false ∧ acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false) := by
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
  have fullFrame : Frame s t3 :=
    (Mem.Store.frame_bump 769 s).trans ((Mem.Store.frame_skip _ t1).trans (Mem.Store.frame_skip _ t2))
  refine ⟨out, t3, ?_, fullFrame, rfl, user.el0, ?_, rfl, rfl, rfl, rfl⟩
  · unfold CreateAccDescDC
    exact (bind_okS init).trans rfl
  · change security0 s.regs = .SS_NonSecure
    simp [security0, noRme, el3]
    exact ns



private theorem branchBind {α β : Type} {p : Prop} [Decidable p] (a b : SailM α) (k : α → SailM β) :
    ((if p then a else b) >>= k) = if p then a >>= k else b >>= k := by split <;> rfl

private theorem cacheFinish_noME (record : CacheRecord) (s : State) :
    NoME (do
      let suppress ← if record.translated && record.cpas == .CPAS_Secure then do
        let permitted ← HaveSecureState ()
        pure !permitted
      else pure false
      if suppress then pure () else CACHE_OP record) s := by
  dsimp only
  split
  · simp only [bind_assoc, pure_bind]
    refine noME_bind (noME_of_ok (haveSecureState_run s)) ?_
    intro permitted t _
    cases permitted <;> exact noME_of_ok rfl
  · exact noME_of_ok rfl

private theorem dcNeeds_frame (base : State) (scope : CacheOpScope) :
    RegsFrameOk (DCInstNeedsTranslation scope) base := by
  unfold DCInstNeedsTranslation
  simp only [show __IMPDEF_boolean "No fault generated for DC operations if PoC is before any level of cache" =
    (pure false : SailM Bool) from rfl,
    show __IMPDEF_boolean "No fault generated for DC operations if PoU is before any level of cache" =
    (pure false : SailM Bool) from rfl, pure_bind]
  have pureFrame (b : Bool) : RegsFrameOk (pure b : SailM Bool) base :=
    RegsFrameOk.ofFrameOk (FrameOk.pureV b)
  rframe_tac

private meta def cacheBindPrefix (goal : Expr) : Expr :=
  let args := goal.getAppArgs
  let action := args[args.size - 1]!
  let bound := action.getAppArgs
  bound[bound.size - 2]!

local elab "dcBeforeTranslation" : tactic => do
  let first := cacheBindPrefix (← Tactic.getMainTarget)
  if (first.find? (fun e => e.isConstOf ``AArch64_TranslateAddress)).isSome then
    throwError "the initial cache queries have finished"

local elab "dcDescriptorPrefix" : tactic => do
  let first := cacheBindPrefix (← Tactic.getMainTarget)
  unless first.getAppFn.isConstOf ``CreateAccDescDC do
    throwError "expected the cache descriptor"

/-- Raw model-error exclusion for the actual data-cache operation on the selected
VA. All table bytes used by its translation are present in ordinary RAM. -/
theorem dcByVa_noME (base : State) (va : BitVec 64) (cachetype : CacheType) (op : CacheOp) (scope : CacheOpScope)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base)
    (faults : ReturnedCacheFaults base)
    (notSW : (scope == .CacheOpScope_SetWay) = false) (notPoE : (scope == .CacheOpScope_PoE) = false)
    (notPoPA : (scope == .CacheOpScope_PoPA) = false) (notInv : (op == .CacheOp_Invalidate) = false)
    (c : Cfg) (cfg : cfgAt base va = some c) (host : c.regime = .Regime_EL20) (ha : c.ha = true)
    (backing : c.epd = false → ∀ a ∈ (c.walkFrom (memOf base) va 4 c.startLevel c.tableBase0 {}).1, DescPresent base a) :
    NoME (AArch64_DC va cachetype op scope) base := by
  have el := ((cycleExecReady_iff base).1 phase).1.user.el0
  have translated (record : CacheRecord) (next : AddressDescriptor → SailM Unit)
      (afterTranslation : ∀ ad s, walkSnapshot s = walkSnapshot base → FaultSafe ad → NoME (next ad) s) :
      NoMEAt base (CreateAccDescDC record >>= fun acc => AArch64_TranslateAddress va acc true 0 >>= next) := by
    intro s regs mem
    have current := Decode.cycleExecReady_sameRegs regs phase
    obtain ⟨acc, t, ran, frame, dc, el, ns, ls64, transaction, nonfault, firstfault⟩ :=
      backedDCDescriptor record s current
    refine noME_bind (noME_of_ok ran) fun a u read => ?_
    rw [ran] at read
    obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj read
    have atRegs := frame.1.trans regs
    have atMem := frame.2.1.trans mem
    have same := congrArg (Footprint.restore walkWrites default) atRegs
    have route : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC ∨ acc.acctype = .AccessType_DCZero :=
      .inl dc
    have backed : c.epd = false → ∀ a ∈ (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).1, DescPresent t a := by
      intro epd a visited
      have memOfEq : memOf t = memOf base := by unfold memOf; rw [atMem]
      rw [memOfEq] at visited
      simpa only [DescPresent, atMem] using backing epd a visited
    refine noME_bind (backedCacheTranslateAddress (Decode.cycleExecReady_sameRegs atRegs phase)
      (vheShapeOfRegs atRegs shape) (cfgAt_some_of_regs cfg atRegs) host ha acc el ns route
      ⟨transaction, nonfault, firstfault, ls64⟩ true 0 backed) fun ad finish actual => ?_
    have post := (translateCache base phase faults va acc true 0 route el ns ls64 t same).2 ad finish actual
    exact afterTranslation ad finish (post.1.trans same) post.2
  have resume (ad : AddressDescriptor) (next : SailM Unit) (s : State)
      (same : walkSnapshot s = walkSnapshot base) (fault : FaultSafe ad)
      (done : ∀ t, NoME next t) :
      NoME (if IsFault ad then AArch64_Abort va ad.fault >>= fun _ => next else next) s := by
    by_cases bad : IsFault ad = true
    · simp only [bad, ite_true]
      obtain ⟨t, actual, _⟩ := gb10_dataAbort_outcome va ad.fault s (execReady_of_snapshot phase same)
        (fault bad).1 (fault bad).2 (cacheWalk_latch same latch) (cacheWalk_matches gb10 same shape.hardware.full)
      exact noME_bind (by simp [NoME, actual, Outcome.of])
        (fun _ _ impossible => by rw [actual] at impossible; cases impossible)
    · simpa only [bad, Bool.false_eq_true, ite_false, pure_bind] using done s
  suffices safe : NoMEAt base (AArch64_DC va cachetype op scope) from safe base rfl rfl
  unfold AArch64_DC
  simp only [notSW, notPoE, notPoPA, notInv, scopePoDPFallback, scopePoPFallback, ite_self, pure_bind,
    Bool.false_eq_true, ↓reduceIte]
  simp only [bind_assoc, pure_bind]
  have secFrame (label : ChoiceLabel) : RegsFrameOk (undefined_SecurityState label ()) base :=
    RegsFrameOk.ofFrameOk (by unfold undefined_SecurityState; frame_tac)
  have cacheFrame (label : ChoiceLabel) : RegsFrameOk (undefined_CacheRecord label ()) base :=
    RegsFrameOk.ofFrameOk (by unfold undefined_CacheRecord; frame_tac)
  have addressFrame : RegsFrameOk (__UNKNOWN_FullAddress ()) base :=
    RegsFrameOk.ofFrameOk (by unfold __UNKNOWN_FullAddress; frame_tac)
  have shareFrame : RegsFrameOk (__UNKNOWN_Shareability ()) base :=
    RegsFrameOk.ofFrameOk (by unfold __UNKNOWN_Shareability; frame_tac)
  have secureFrame : RegsFrameOk (HaveSecureState ()) base :=
    fun s _ => ⟨_, _, haveSecureState_run s, Frame.refl s⟩
  have asid := asidFrame base phase shape
  have vmid := vmid_ok base (cssFrame base phase)
  have inHost := currentHostFrame base el
  have needs := dcNeeds_frame base scope
  have pureFrame {α : Type} (value : α) : RegsFrameOk (pure value : SailM α) base :=
    RegsFrameOk.ofFrameOk (FrameOk.pureV value)
  change NoMEAt base (Bind.bind _ _)
  repeat' first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | (dcDescriptorPrefix; refine translated _ _ ?_)
        | (dcBeforeTranslation; refine bindFrame (by rframe_tac; done) (fun _ => ?_))
        | rw [branchBind])
    | (ev_head ite; apply noMEBranch <;> intro)
    | (ev_head CACHE_OP; exact fun _ _ _ => noME_of_ok rfl)
    | (ev_head Pure.pure; exact fun _ _ _ => noME_of_ok rfl)
  simp only [bind_assoc]
  change NoMEAt base (CreateAccDescDC _ >>= _)
  refine translated _ _ ?_
  intro ad s same fault
  simp only [bind_assoc, branchBind, pure_bind]
  exact resume ad _ s same fault (cacheFinish_noME _)

end IsaWitness.Chip.GB10.CacheMaintenance
end
