/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheBackedTranslate
public import IsaWitness.Chip.GB10.InstructionCacheMaintenancePhase
import all IsaWitness.Chip.GB10.InstructionCacheMaintenancePhase
import all IsaWitness.Chip.GB10.SysCacheQueryNoME
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntrySveQueries
import all IsaWitness.Chip.GB10.CacheMaintenancePhase
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME

public section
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

private theorem backedICDescriptor (c : CacheRecord) (s : State) (phase : CycleExecReady s) :
    Runs (CreateAccDescIC c) s (fun acc t => Frame s t ∧
      acc.acctype = .AccessType_IC ∧ acc.el = EL0 ∧ acc.ss = .SS_NonSecure ∧ acc.ls64 = false ∧ acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false) := by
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
  have fullFrame : Frame s t3 :=
    (Mem.Store.frame_bump 769 s).trans ((Mem.Store.frame_skip _ t1).trans (Mem.Store.frame_skip _ t2))
  refine ⟨out, t3, ?_, fullFrame, rfl, user.el0, ?_, rfl, rfl, rfl, rfl⟩
  · unfold CreateAccDescIC
    exact (bind_okS init).trans rfl
  · change security0 s.regs = .SS_NonSecure
    simp [security0, noRme, el3]
    exact ns

private theorem currentHostFrame (base : State) (el : base.regs.PSTATE.EL = EL0) :
    RegsFrameOk (IsInHost ()) base := by
  intro s same
  have atEl : s.regs.PSTATE.EL = EL0 := same ▸ el
  have observed : IsInHost () s = .ok (elIsInHost0 s).1 (elIsInHost0 s).2 := by
    unfold IsInHost
    exact (bind_okS (show (readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s from rfl)).trans
      (atEl.symm ▸ elIsInHost0_run s)
  refine ⟨_, _, observed, ?_⟩
  unfold elIsInHost0
  split
  · exact Frame.refl s
  · dsimp only
    split
    · exact elUsing_frame EL2 s
    · split <;> exact (elUsing_frame EL2 s).trans (el2Enabled_frame (elUsing EL2 s).2)

private theorem asidFrame (base : State) (phase : CycleExecReady base) (shape : VheWitnessShape base) :
    RegsFrameOk (ASID_read ()) base := by
  intro s same
  have phase := Decode.cycleExecReady_sameRegs same phase
  have shape := vheShapeOfRegs same shape
  have enabled := executionHost s phase shape
  let t := (el2Enabled s).2
  let u := (elUsing EL2 t).2
  have frames := (el2Enabled_frame s).trans (elUsing_frame EL2 t)
  have user := ((cycleExecReady_iff s).1 phase).1.user
  have query : EL2Enabled () s = .ok true t := by rw [el2Enabled_run, enabled]
  have mode : ELUsingAArch32 EL2 t = .ok false u :=
    elUsingAbove_run EL2 t ((el2Enabled_regs s).symm ▸ user.noAArch32Above) (by decide)
  have hcr : Register.HCR_EL2.get u.regs = vheHcr := frames.1.symm ▸ shape.hcr
  have bits : ((_get_HCR_EL2_Type_E2H vheHcr +++ _get_HCR_EL2_Type_TGE vheHcr) == 0b11#2) = true := rfl
  unfold ASID_read
  simp only [bind, EStateM.bind, query, mode, pure, EStateM.pure, Bool.not_false, ↓reduceIte,
    PreSail.readReg_apply, hcr, bits]
  split <;> exact ⟨_, u, rfl, frames⟩

private def NoMEAt {α : Type} (base : State) (a : SailM α) : Prop :=
  ∀ s, s.regs = base.regs → s.mem = base.mem → NoME a s

private theorem bindFrame {α β : Type} {base : State} {a : SailM α} {k : α → SailM β}
    (pre : RegsFrameOk a base) (next : ∀ v, NoMEAt base (k v)) : NoMEAt base (a >>= k) := by
  intro s regs mem
  obtain ⟨v, u, actual, frame⟩ := pre s regs
  exact noME_bind (noME_of_ok actual) fun y t got => by
    rw [actual] at got
    obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj got
    exact next v u (frame.1.trans regs) (frame.2.1.trans mem)

private theorem framedBranch {α : Type} {base : State} {a b : SailM α} {p : Prop} [Decidable p]
    (yes : RegsFrameOk a base) (no : RegsFrameOk b base) : RegsFrameOk (if p then a else b) base := by
  split <;> assumption

private theorem noMEBranch {α : Type} {base : State} {a b : SailM α} {p : Prop} [Decidable p]
    (yes : p → NoMEAt base a) (no : ¬p → NoMEAt base b) : NoMEAt base (if p then a else b) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

/-- The actual IC IVAU operation requires backing only at its selected VA. -/
theorem icByVa_noME (base : State) (va : BitVec 64) (phase : CycleExecReady base)
    (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) (faults : ReturnedCacheFaults base)
    (c : Cfg) (cfg : cfgAt base va = some c) (host : c.regime = .Regime_EL20) (ha : c.ha = true)
    (backing : c.epd = false → ∀ a ∈ (c.walkFrom (memOf base) va 4 c.startLevel c.tableBase0 {}).1, DescPresent base a) :
    NoME (AArch64_IC__1 va .CacheOpScope_PoU) base := by
  have el := ((cycleExecReady_iff base).1 phase).1.user.el0
  have translated (record : CacheRecord) (next : AddressDescriptor → SailM Unit)
      (afterTranslation : ∀ ad s, walkSnapshot s = walkSnapshot base → FaultSafe ad → NoME (next ad) s) :
      NoMEAt base (CreateAccDescIC record >>= fun acc => AArch64_TranslateAddress va acc true 0 >>= next) := by
    intro s regs mem
    have current := Decode.cycleExecReady_sameRegs regs phase
    obtain ⟨acc, t, ran, frame, ic, el, ns, ls64, transaction, nonfault, firstfault⟩ :=
      backedICDescriptor record s current
    refine noME_bind (noME_of_ok ran) fun a u read => ?_
    rw [ran] at read
    obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj read
    have atRegs := frame.1.trans regs
    have atMem := frame.2.1.trans mem
    have same := congrArg (Footprint.restore walkWrites default) atRegs
    have route : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC ∨ acc.acctype = .AccessType_DCZero :=
      .inr (.inl ic)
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
    · simpa only [bad, Bool.false_eq_true, ite_false] using done s
  suffices safe : NoMEAt base (AArch64_IC__1 va .CacheOpScope_PoU) from safe base rfl rfl
  unfold AArch64_IC__1
  simp only [show (CacheOpScope.CacheOpScope_PoU == .CacheOpScope_ALLU) = false from rfl,
    show (CacheOpScope.CacheOpScope_PoU == .CacheOpScope_ALLUIS) = false from rfl, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, Bool.not_true, icNeeds, liftPure, pure_bind]
  simp only [← liftPure, ← liftIte, ← liftBind, runLift]
  simp only [show (CacheOpScope.CacheOpScope_PoU == .CacheOpScope_PoU) = true from rfl]
  have secFrame (label : ChoiceLabel) : RegsFrameOk (undefined_SecurityState label ()) base :=
    RegsFrameOk.ofFrameOk (by unfold undefined_SecurityState; frame_tac)
  have cacheFrame (label : ChoiceLabel) : RegsFrameOk (undefined_CacheRecord label ()) base :=
    RegsFrameOk.ofFrameOk (by unfold undefined_CacheRecord; frame_tac)
  have checkedAssert (message : String) : RegsFrameOk (ArmFull.assert true message) base :=
    fun s _ => ⟨(), s, rfl, Frame.refl s⟩
  have asid := asidFrame base phase shape
  have vmid := vmid_ok base (cssFrame base phase)
  have inHost := currentHostFrame base el
  change NoMEAt base (Bind.bind _ _)
  repeat' first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | refine translated _ _ ?_
        | refine bindFrame (by rframe_tac; done) (fun _ => ?_))
  intro ad s same fault
  exact resume ad _ s same fault (fun _ => noME_of_ok rfl)

end IsaWitness.Chip.GB10.CacheMaintenance
end
