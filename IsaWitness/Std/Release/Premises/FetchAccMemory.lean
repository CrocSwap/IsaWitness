/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Memory.Internal.MpamIFetch
public import IsaWitness.Std.Arch.Fetch.FetchTransport
public import IsaWitness.Std.UserView.Cycle.Internal.CyclePending

public import IsaWitness.Std.Release.Premises.FetchAccRegs
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
import all IsaWitness.Std.Release.Premises.Defs
import all IsaWitness.Std.Base.Run.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.UserView
namespace IsaWitness.Std.Release
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1600000

private def SharedDraw {α : Type} (m : SailM α) : Prop :=
  ∀ s t, t.choiceState = s.choiceState → ∃ a, m s = .ok a s ∧ m t = .ok a t

private theorem drawBind {α β : Type} {m : SailM α} {k : α → SailM β}
    (x : SharedDraw m) (y : ∀ a, SharedDraw (k a)) : SharedDraw (m >>= k) := by
  intro s t h
  obtain ⟨a, hs, ht⟩ := x s t h
  obtain ⟨b, bs, bt⟩ := y a s t h
  exact ⟨b, by simp only [bind, EStateM.bind, hs, bs], by simp only [bind, EStateM.bind, ht, bt]⟩

private theorem drawPure {α : Type} (v : α) : SharedDraw (pure v) := fun _ _ _ => ⟨_, rfl, rfl⟩

private theorem drawChoice (p : Sail.Primitive) (l : ChoiceLabel) :
    SharedDraw (PreSail.chooseAt p l) := by
  intro s t h
  simp only [PreSail.chooseAt, bind, EStateM.bind, pure, EStateM.pure, get, getThe,
    MonadStateOf.get, EStateM.get, h]
  exact ⟨_, rfl, rfl⟩

private theorem drawRaw (l : ChoiceLabel) : SharedDraw (undefined_AccessDescriptor l ()) := by
  simp only [undefined_AccessDescriptor, undefined_AccessType, undefined_SecurityState,
    undefined_MemAtomicOp, undefined_CacheOp, undefined_CacheOpScope, undefined_CacheType,
    undefined_VARange, undefined_MPAMinfo, undefined_PARTIDspaceType,
    internal_pick_at, PreSail.internal_pick_at, undefined_bool_at,
    PreSail.undefined_bool_at, undefined_bitvector_at, PreSail.undefined_bitvector_at]
  repeat' first | exact drawChoice _ _ | exact drawPure _ | apply drawBind | intro

private theorem drawSame (s t : State) (oracle : t.choiceState = s.choiceState)
    (label : t.choiceOcc.getD 769 0 = s.choiceOcc.getD 769 0) :
    ∃ a, undefined_AccessDescriptor (nextLabel 769 s) () (bumpState 769 s) = .ok a (bumpState 769 s) ∧
      undefined_AccessDescriptor (nextLabel 769 t) () (bumpState 769 t) = .ok a (bumpState 769 t) := by
  have o : (bumpState 769 t).choiceState = (bumpState 769 s).choiceState := oracle
  have l : nextLabel 769 t = nextLabel 769 s := by unfold nextLabel; rw [label]
  rw [l]
  exact drawRaw _ _ _ o

private theorem fetchSample {s : State} (hel : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : s.regs.PSTATE.nRW = 0#1) (valid : SecurityEncodingValid s.regs)
    (nonsecure : security0 s.regs = .SS_NonSecure)
    (sample : AccessDescriptor)
    (draw : undefined_AccessDescriptor (nextLabel 769 s) () (bumpState 769 s) =
      .ok sample (bumpState 769 s)) :
    ifetchAcc s = some { sample with
      acctype := .AccessType_IFETCH, el := EL0, ss := .SS_NonSecure,
      acqsc := false, acqpc := false, relsc := false, limitedordered := false, exclusive := false,
      rcw := false, rcws := false, atomicop := false, nontemporal := false, read := false,
      write := false, pan := false, nonfault := false, firstfault := false, first := false,
      contiguous := false, streamingsve := false, ls64 := false, mops := false, a32lsmd := false,
      tagchecked := false, tagaccess := false, transactional := false, mpam := mpamIFetch0 s.regs } := by
  let t := bumpState 769 s
  let u := security0State t
  have ht : t.regs = s.regs := bump_regs _ _
  have hu : u.regs = s.regs := by
    change (security0State t).regs = _
    rw [security0State_eq t (ht.symm ▸ h32)]
    exact (skipState_regs _ _).trans ht
  have sec : SecurityStateAtEL EL0 t = .ok .SS_NonSecure u := by
    rw [securityStateAtEL0_run t (ht.symm ▸ h32) (ht.symm ▸ valid), ht, nonsecure]
  have mpam : GenMPAMcurEL .AccessType_IFETCH u =
      .ok (mpamIFetch0 s.regs) (skipState (mpamIFetch0Sites s.regs) u) := by
    unfold GenMPAMcurEL
    have read : (readReg Register.PSTATE : SailM ProcState) u = .ok s.regs.PSTATE u := by
      change EStateM.Result.ok u.regs.PSTATE u = _
      rw [hu]
    simp only [bind, EStateM.bind, read, hel, genMpamIFetch_run _ h32 h64 u hu valid hn]
  change undefined_AccessDescriptor (nextLabel 769 s) () t = .ok sample t at draw
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok s.regs.PSTATE t := by
    change EStateM.Result.ok t.regs.PSTATE t = _
    rw [ht]
  unfold ifetchAcc runVal CreateAccDescIFetch NewAccDesc
  simp only [bind, EStateM.bind, occLabel_run, show bumpState 769 s = t from rfl, draw,
    read, hel, sec, mpam, pure, EStateM.pure]

public theorem ifetchAcc_of_same_draw {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (sc : InScope s va acc c) (regs : t.regs = s.regs) (oracle : t.choiceState = s.choiceState)
    (label : t.choiceOcc.getD 769 0 = s.choiceOcc.getD 769 0) :
    ifetchAcc t = ifetchAcc s := by
  obtain ⟨a, hs, ht⟩ := drawSame s t oracle label
  obtain ⟨valid, ns⟩ := scope_security sc
  rw [fetchSample sc.execEL0 sc.noA32 sc.aa64el0 sc.aarch64 valid ns a hs,
    fetchSample (s := t) (regs.symm ▸ sc.execEL0) (regs.symm ▸ sc.noA32)
      (regs.symm ▸ sc.aa64el0) (regs.symm ▸ sc.aarch64) (regs.symm ▸ valid) (regs.symm ▸ ns) a ht, regs]

public theorem RunPremises.of_same_draw {s t : State} {c : Cfg} {acc : AccessDescriptor}
    (h : RunPremises s c acc) (regs : t.regs = s.regs) (oracle : t.choiceState = s.choiceState)
    (label : t.choiceOcc.getD 769 0 = s.choiceOcc.getD 769 0)
    (kept : WalkBytesKept s t s.regs._PC acc c)
    (code : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4,
        ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome) :
    RunPremises t c acc := by
  have sc : InScope s s.regs._PC acc c := by cases h.tr <;> assumption
  exact h.of_walk_kept regs ((ifetchAcc_of_same_draw sc regs oracle label).trans h.hacc) kept code

end IsaWitness.Std.Release
