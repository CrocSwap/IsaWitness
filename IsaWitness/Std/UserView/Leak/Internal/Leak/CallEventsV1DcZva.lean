/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1NonMem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallPure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysFrames.F03
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkNoExplicit
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleTranslateAux
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Oracle
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Descriptor
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.MPAM
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Kit.SysTableCore
import IsaWitness.Std.Model.Closure.Core.Defs
import IsaWitness.Std.Kit.LoadStore.RegOffset
import IsaWitness.Std.Arch.Exception.Feat
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame

/-!
# `CallEventsV1`: DC ZVA has no explicit data bytes (ok path, decision 240)

`UserSysOp.dcZva x` (`DC ZVA, Xx`) at EL0 under `DataMemRelease`: a run that returns appends events with no explicit
data bytes (`runBytes s t = []`). The run is the system-access check (the identity with FEAT_TME absent), the
EL0 / VHE / fine-grained trap gates of `DC_ZVA_SysOpsWrite` (each trap never returns), then `AArch64_MemZero`:
one translation of the block (walk events only, non-explicit and outside GIC under `DataMemRelease`) and one
byte-sized `PhysMemWrite` per byte with access type `DCZero` (kind `AK_arch (SAcc_DCZero ())`, which
`isExplicitV2` drops; `m2_dcZero_events`). With MTE2 absent the tag paths are not taken.

The IM side (the block `dcZvaBlock` and `zvaBytes` in `obsOfV2`) is CertiFFI's; this module is the real side.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 40000

/-! ## Read-only actions, and runs with no explicit data events -/

private theorem readReg_ok {α : Type} {r : RegisterRef Regs α} {s t : State} {a : α}
    (h : (ArmFull.readReg r : SailM α) s = .ok a t) : t = s := by
  simp only [ArmFull.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    Bind.bind, EStateM.bind, EStateM.get, EStateM.pure, pure] at h
  cases h
  rfl

/-- An action that returns keeps the registers, the memory and the event log. -/
private def RO {α : Type} (m : SailM α) : Prop :=
  ∀ s a t, m s = .ok a t → t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events

private theorem ro_pure {α : Type} (a : α) : RO (Pure.pure a : SailM α) := by
  intro s b t h
  obtain ⟨_, ht⟩ := pure_ok_elim h
  rw [ht]
  exact ⟨rfl, rfl, rfl⟩

private theorem ro_bind {α β : Type} {x : SailM α} {k : α → SailM β} (hx : RO x) (hk : ∀ a, RO (k a)) :
    RO (x >>= k) := by
  intro s b t h
  obtain ⟨a, u, hxu, hku⟩ := bind_ok_elim h
  obtain ⟨r1, m1, e1⟩ := hx s a u hxu
  obtain ⟨r2, m2, e2⟩ := hk a u b t hku
  exact ⟨r2.trans r1, m2.trans m1, e2.trans e1⟩

private theorem ro_ite {α : Type} (c : Prop) [Decidable c] {x y : SailM α} (hx : RO x) (hy : RO y) :
    RO (if c then x else y) := by
  split
  · exact hx
  · exact hy

private theorem ro_readReg {α : Type} (r : RegisterRef Regs α) : RO (ArmFull.readReg r : SailM α) := by
  intro s a t h
  rw [readReg_ok h]
  exact ⟨rfl, rfl, rfl⟩

private theorem ro_assert (c : Bool) (msg : String) : RO (ArmFull.assert c msg) := by
  intro s a t h
  rw [(assert_ok_elim c msg h).2]
  exact ⟨rfl, rfl, rfl⟩

private theorem ro_noOk {α : Type} {m : SailM α} (h : ∀ s a t, m s ≠ .ok a t) : RO m :=
  fun s a t hr => absurd hr (h s a t)

private theorem ro_lqp {α : Type} {m : SailM α} (h : LowEqPureAction m) : RO m := by
  intro s a t hr
  obtain ⟨_, he, _, hr', _, hm', _, _⟩ := h.ok (fun _ => False) s s t t a a (lowEq_refl_local _ s) hr hr
  exact ⟨hr', hm', he⟩

/-- From states with the registers and memory of `s0`, a returning run appends no explicit data event. -/
private def ZS (s0 : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s a t, s.regs = s0.regs → s.mem = s0.mem → m s = .ok a t →
    EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = []

private theorem zs_bind_ro {s0 : State} {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : RO m) (hk : ∀ a, ZS s0 (k a)) : ZS s0 (m >>= k) := by
  intro s b t hr hmem h
  obtain ⟨a, u, hmu, hku⟩ := bind_ok_elim h
  obtain ⟨hru, hmu', he⟩ := hm s a u hmu
  obtain ⟨hp, hd⟩ := hk a u b t (hru.trans hr) (hmu'.trans hmem) hku
  have hdel : eventDelta s t = eventDelta u t := by simp [eventDelta, he]
  exact ⟨(EventsPrefix.of_eq he).trans hp, by rw [hdel]; exact hd⟩

private theorem zs_ite {s0 : State} {α : Type} (c : Prop) [Decidable c] {x y : SailM α}
    (hx : ZS s0 x) (hy : ZS s0 y) : ZS s0 (if c then x else y) := by
  split
  · exact hx
  · exact hy

private theorem zs_noOk {s0 : State} {α : Type} {m : SailM α} (h : ∀ s a t, m s ≠ .ok a t) : ZS s0 m :=
  fun s a t _ _ hr => absurd hr (h s a t)

private theorem zs_pure {s0 : State} {α : Type} (a : α) : ZS s0 (Pure.pure a : SailM α) := by
  intro s b t _ _ h
  obtain ⟨_, ht⟩ := pure_ok_elim h
  rw [ht]
  exact ⟨EventsPrefix.refl _, by simp [eventDelta, dataVATraceV2_nil]⟩

/-- A first action with a known value and no state change. -/
private theorem bind_ok_val {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State} {b : β} (v : α)
    (h : (x >>= k) s = .ok b t) (hx : ∀ a u, x s = .ok a u → a = v ∧ u = s) : k v s = .ok b t := by
  obtain ⟨a, u, hxa, hk⟩ := bind_ok_elim h
  obtain ⟨ha, hu⟩ := hx a u hxa
  rw [ha, hu] at hk
  exact hk

/-! ## One byte of the zeroing loop -/

/-- A byte-sized `PhysMemWrite` with access type `DCZero` returns `Fault_None`, keeps the registers and logs no
explicit data event (one byte is never the 4-byte GIC write; the UART write logs nothing). -/
private theorem physMemWrite_dcZero (ad : AddressDescriptor) (acc : AccessDescriptor) (v : BitVec (8 * 1))
    (hk : acc.acctype = .AccessType_DCZero) (s t : State) (ret : PhysMemRetStatus)
    (h : PhysMemWrite ad 1 acc none v s = .ok ret t) :
    ret = CreatePhysMemRetStatus .Fault_None ∧ t.regs = s.regs ∧ EventsPrefix s t ∧
      dataVATraceV2 (eventDelta s t) = [] := by
  unfold PhysMemWrite at h
  dsimp only at h
  split at h
  · next hc => simp at hc
  · split at h
    · obtain ⟨hret, ht⟩ := pure_ok_elim h
      rw [ht]
      exact ⟨hret, rfl, EventsPrefix.refl _, by simp [eventDelta, dataVATraceV2_nil]⟩
    · obtain ⟨w, u, o, h'⟩ := bind_ok_elim h
      obtain ⟨hret, ht⟩ := pure_ok_elim h'
      rw [ht]
      let req := write_request acc none 1 ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v)
      have hr := Mem.Store.sailMemWrite_run req (Sail.BitVec.castWidth v) rfl s
      have ho : (PreSail.sail_mem_write req : SailM _) s = .ok w u := o
      rw [hr] at ho
      cases ho
      let ev : Event := .memWrite req.pa.toNat 1 (req.va.map (·.toNat)) req.access_kind req.value req.tag
      have ha : (s.events.push ev).toList = s.events.toList ++ [ev] := by simp
      refine ⟨by simpa using hret, rfl, EventsPrefix.of_append ha, ?_⟩
      rw [eventDelta_of_append ha]
      simp [ev, req, dataVATraceV2, write_request, AccessDescriptor_to_Access_kind, hk, isExplicitV2]

/-- The zeroing loop: registers fixed, no explicit data events. -/
private theorem dz_forIn {β : Type} (range : IntRange) (init : β) (body : Int → β → SailM (ForInStep β))
    (R : Regs)
    (hb : ∀ i b s r t, s.regs = R → body i b s = .ok r t →
      t.regs = R ∧ EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = []) :
    ∀ s b' t, s.regs = R → forIn range init body s = .ok b' t →
      t.regs = R ∧ EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [] := by
  intro s b' t hs hrun
  change IntRange.forIn'.loop range (fun i _ b => body i b) init range.start _ s = .ok b' t at hrun
  suffices ∀ (b : β) (idx : Int) (al : _) (s : State), s.regs = R →
      IntRange.forIn'.loop range (fun i _ b => body i b) b idx al s = .ok b' t →
      t.regs = R ∧ EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [] from
    this init range.start _ s hs hrun
  intro b idx al
  induction b, idx, al using IntRange.forIn'.loop.induct range with
  | case1 b idx al mem ih =>
    intro s hs hr
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem] at hr
    obtain ⟨st, u, hst, hc⟩ := bind_ok_elim hr
    obtain ⟨hru, hpu, du⟩ := hb idx b s st u hs hst
    cases st with
    | done a =>
      obtain ⟨_, ht⟩ := pure_ok_elim hc
      rw [ht]
      exact ⟨hru, hpu, du⟩
    | yield a =>
      obtain ⟨hrt, hpt, dt⟩ := ih a u hru hc
      refine ⟨hrt, hpu.trans hpt, ?_⟩
      rw [hpu.eventDelta_append hpt, dataVATraceV2_append, du, dt]
      rfl
  | case2 b idx al out =>
    intro s hs hr
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out] at hr
    obtain ⟨_, ht⟩ := pure_ok_elim hr
    rw [ht]
    exact ⟨hs, EventsPrefix.refl _, by simp [eventDelta, dataVATraceV2_nil]⟩

/-! ## `CreateAccDescDCZero` -/

private theorem sync_newAccDesc_dcZero : SyncPair (NewAccDesc .AccessType_DCZero) := by
  refine syncPair_of_checked_proj ?_ (sysFrame_newAccDesc .AccessType_DCZero)
  exact checkedNewDescriptorFromQueries .AccessType_DCZero C6WalkQueryLeaf.ArmFull.Functions.SecurityStateAtEL
    (checkedCurrentMPAM .AccessType_DCZero (checked_genMpam .AccessType_DCZero))

private theorem createAccDescDCZero_ok (ta tc : Bool) (s t : State) (acc : AccessDescriptor)
    (htme : featureAt s.regs .FEAT_TME = false) (hel : s.regs.PSTATE.EL = EL0)
    (h : CreateAccDescDCZero ta tc s = .ok acc t) :
    acc.acctype = .AccessType_DCZero ∧ acc.el = EL0 ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events := by
  unfold CreateAccDescDCZero at h
  obtain ⟨a0, s1, o1, h1⟩ := bind_ok_elim h
  have hty := newAccDesc_acctype _ _ _ _ o1
  have hel0 := newAccDesc_el hel o1
  obtain ⟨_, he1, _, hm1, _, hr1, _, _⟩ :=
    sync_newAccDesc_dcZero.apply (lowEq_refl_local (fun _ => False) s) o1 o1
  obtain ⟨b, s2, o2, h2⟩ := bind_ok_elim h1
  have o2' := bind_ok_val false o2 (fun a u hx => haveTME_false (by rw [hr1]; exact htme) hx)
  have hs2 : b = false ∧ s2 = s1 := by
    split at o2'
    · next hc => simp at hc
    · exact pure_ok_elim o2'
  rw [hs2.2] at h2
  obtain ⟨hacc, ht⟩ := pure_ok_elim h2
  rw [ht, hacc]
  exact ⟨hty, hel0, hr1, hm1, he1⟩

/-! ## `AArch64_DataMemZero` and `AArch64_MemZero` -/

private theorem dataMemZero_zs (s0 : State) (hrel : DataMemRelease s0) (regval va : BitVec 64)
    (acc : AccessDescriptor) (size : Int) (hk : acc.acctype = .AccessType_DCZero) (hel : acc.el = EL0)
    (s t : State) (hr : s.regs = s0.regs) (hm : s.mem = s0.mem)
    (h : AArch64_DataMemZero regval va acc size s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [] := by
  have hmte : featureAt s.regs .FEAT_MTE2 = false := by rw [hr]; exact hrel.ctrl.mte2Off
  unfold AArch64_DataMemZero at h
  -- the undefined status
  obtain ⟨ms, s1, o1, h1⟩ := bind_ok_elim h
  obtain ⟨_, he1, _, hr1, _, hm1, _, _⟩ :=
    (lqp_bind (lqp_occLabel 1677) fun l => lqp_undefined_PhysMemRetStatus l).ok (fun _ => False) s s s1 s1 ms ms
      (lowEq_refl_local _ s) o1 o1
  -- tag access, MTE2 absent
  obtain ⟨w1, s2, o2, h2⟩ := bind_ok_elim h1
  have o2' := bind_ok_val false o2 (fun a u hx => haveMTE2Ext_false (by rw [hr1]; exact hmte) hx)
  obtain ⟨hw1, hs2⟩ := pure_ok_elim o2'
  subst hw1
  rw [hs2] at h2
  obtain ⟨acc2, s3, o3, h3⟩ := bind_ok_elim h2
  have hs3 : acc2 = acc ∧ s3 = s1 := by
    split at o3
    · next hc => simp at hc
    · exact pure_ok_elim o3
  rw [hs3.1, hs3.2] at h3
  -- tag check, MTE2 absent
  obtain ⟨w4, s4, o4, h4⟩ := bind_ok_elim h3
  have o4' := bind_ok_val false o4 (fun a u hx => haveMTE2Ext_false (by rw [hr1]; exact hmte) hx)
  obtain ⟨hw4, hs4⟩ := pure_ok_elim o4'
  subst hw4
  rw [hs4] at h4
  obtain ⟨acc3, s5, o5, h5⟩ := bind_ok_elim h4
  have hs5 : acc3 = acc ∧ s5 = s1 := by
    split at o5
    · next hc => simp at hc
    · exact pure_ok_elim o5
  rw [hs5.1, hs5.2] at h5
  -- the translation
  obtain ⟨ad, s6, o6, h6⟩ := bind_ok_elim h5
  have hr5 : s1.regs = s0.regs := hr1.trans hr
  have hm5 : s1.mem = s0.mem := hm1.trans hm
  have hts : TScope s1 := tscope_of_regs_eq (dataMemRelease_tscope hrel) hr5
  obtain ⟨hp6, hng6⟩ := translateAddress_nonGicNonExplicit va acc true size hel s1 s6 ad
    hts.1.1 hts.1.2 hts.2.1 hts.2.2.1 hts.2.2.2 o6
  have hd6 : dataVATraceV2 (eventDelta s1 s6) = [] :=
    (nonGicNonExplicit_to_dataVATraceV2_nil hng6
      (hrel.ctrl.noGicWalk s1 va acc true size ad s6 hm5 hel o6)).2.2
  have hfi6 : s6.regs.FeatureImpl = s0.regs.FeatureImpl :=
    (translateAddress_preservesReleaseCtrl va acc true size o6).1.trans (congrArg Regs.FeatureImpl hr5)
  -- a translation fault aborts
  dsimp only at h6
  split at h6
  · exfalso
    obtain ⟨_, _, o7, _⟩ := bind_ok_elim h6
    obtain ⟨_, _, _, hab⟩ := bind_ok_elim o7
    split at hab <;> exact abort_noOk _ _ _ _ _ hab
  -- no transactional memory
  obtain ⟨w7, s8, o8, h8⟩ := bind_ok_elim h6
  obtain ⟨hw7, hs8⟩ := haveTME_false (by rw [featureAt_congr hfi6]; exact hrel.ctrl.tmeOff) o8
  subst hw7
  rw [hs8] at h8
  try dsimp only at h8
  split at h8
  · next hc => simp at hc
  have h9 := h8
  -- the byte loop
  try dsimp only at h9
  obtain ⟨pv, s10, o10, h10⟩ := bind_ok_elim h9
  obtain ⟨lv, s11, olv, o11⟩ := bind_ok_elim o10
  obtain ⟨_, hs10⟩ := pure_ok_elim o11
  rw [← hs10] at olv
  obtain ⟨_, hp10, hd10⟩ := dz_forIn _ _ _ s6.regs (fun i b u r v hu hb => by
      obtain ⟨w11, u2, o11', hb2⟩ := bind_ok_elim hb
      have o11'' := bind_ok_val false o11' (fun a u' hx =>
        haveMTE2Ext_false (by rw [hu, featureAt_congr hfi6]; exact hrel.ctrl.mte2Off) hx)
      obtain ⟨hw11, hu2⟩ := pure_ok_elim o11''
      subst hw11
      rw [hu2] at hb2
      split at hb2
      · next hc => simp at hc
      obtain ⟨w14, u4, o14, hb4⟩ := bind_ok_elim hb2
      obtain ⟨hret, hr14, hp14, hd14⟩ := physMemWrite_dcZero _ _ _ hk _ _ _ o14
      subst hret
      split at hb4
      · next hc => exact absurd hc (by decide)
      obtain ⟨_, u5, o15, hb5⟩ := bind_ok_elim hb4
      obtain ⟨_, hu5⟩ := pure_ok_elim o15
      rw [hu5] at hb5
      obtain ⟨_, hv⟩ := pure_ok_elim hb5
      rw [hv]
      exact ⟨hr14.trans hu, hp14, hd14⟩) s6 lv s10 rfl olv
  obtain ⟨_, ht⟩ := pure_ok_elim h10
  rw [ht]
  refine ⟨(EventsPrefix.of_eq he1).trans (hp6.trans hp10), ?_⟩
  have hdel : eventDelta s s10 = eventDelta s1 s6 ++ eventDelta s6 s10 := by
    rw [show eventDelta s s10 = eventDelta s1 s10 by simp [eventDelta, he1]]
    exact hp6.eventDelta_append hp10
  rw [hdel, dataVATraceV2_append, hd6, hd10]
  rfl

private theorem memZero_zs (s0 : State) (hrel : DataMemRelease s0) (x : BitVec 64) :
    ZS s0 (AArch64_MemZero x .CacheType_Data) := by
  intro s a t hr hm h
  unfold AArch64_MemZero at h
  obtain ⟨dz, s1, o1, h1⟩ := bind_ok_elim h
  rw [readReg_ok o1] at h1
  dsimp only at h1
  obtain ⟨_, s2, o2, h2⟩ := bind_ok_elim h1
  rw [(assert_ok_elim _ _ o2).2] at h2
  obtain ⟨w1, s3, o3, h3⟩ := bind_ok_elim h2
  obtain ⟨hw1, hs3⟩ := haveMTE2Ext_false (by rw [hr]; exact hrel.ctrl.mte2Off) o3
  subst hw1
  rw [hs3] at h3
  try dsimp only at h3
  simp only [Bool.false_eq_true, ↓reduceIte] at h3
  have hnt : (BEq.beq CacheType.CacheType_Data CacheType.CacheType_Tag ||
      BEq.beq CacheType.CacheType_Data CacheType.CacheType_Data_Tag) = false := by decide
  have hd : (BEq.beq CacheType.CacheType_Data CacheType.CacheType_Data ||
      BEq.beq CacheType.CacheType_Data CacheType.CacheType_Data_Tag) = true := by decide
  obtain ⟨acc, s5, o5, h5⟩ := bind_ok_elim h3
  obtain ⟨hk, hel, hr5, hm5, he5⟩ := createAccDescDCZero_ok _ _ s s5 acc
    (by rw [hr]; exact hrel.ctrl.tmeOff) (by rw [hr]; exact hrel.ctrl.atEL0) o5
  simp only [hnt, hd, Bool.false_eq_true, ↓reduceIte] at h5
  obtain ⟨hp, hdv⟩ := dataMemZero_zs s0 hrel _ _ acc _ hk hel s5 t (hr5.trans hr) (hm5.trans hm) h5
  have hdel : eventDelta s t = eventDelta s5 t := by simp [eventDelta, he5]
  exact ⟨(EventsPrefix.of_eq he5).trans hp, by rw [hdel]; exact hdv⟩

/-! ## `DC_ZVA_SysOpsWrite`: the trap gates, then `AArch64_MemZero` -/

private theorem ro_of_run {α : Type} {m : SailM α} (f : State → α) (h : ∀ s, m s = .ok (f s) s) : RO m := by
  intro s a t hr
  rw [h s] at hr
  cases hr
  exact ⟨rfl, rfl, rfl⟩

private theorem ro_throw {α : Type} (e : Sail.Error exception) : RO (throw e : SailM α) :=
  ro_lqp (lqp_throw e)

private theorem ro_occLabel (n : Nat) : RO (ArmFull.occLabel n : SailM ChoiceLabel) :=
  ro_lqp (lqp_occLabel n)

private theorem ro_map {α β : Type} (f : α → β) {x : SailM α} (hx : RO x) : RO (f <$> x) := by
  intro s b t h
  rw [← bind_pure_comp] at h
  exact ro_bind hx (fun a => ro_pure (f a)) s b t h

private theorem ro_occ (n : Nat) : RO (PreSail.occLabel n : SailM ChoiceLabel) := by
  intro s a t h
  cases h
  exact ⟨rfl, rfl, rfl⟩

private theorem ro_chooseAt (p : Sail.Primitive) (l : ChoiceLabel) : RO (PreSail.chooseAt p l : SailM p.reflect) := by
  intro s a t h
  cases h
  exact ⟨rfl, rfl, rfl⟩

private theorem ro_dite {α : Type} (c : Prop) [Decidable c] {x : c → SailM α} {y : ¬ c → SailM α}
    (hx : ∀ h, RO (x h)) (hy : ∀ h, RO (y h)) : RO (dite c x y) := by
  by_cases hc : c
  · rw [dif_pos hc]; exact hx hc
  · rw [dif_neg hc]; exact hy hc

private theorem ro_readRegP {α : Type} (r : RegisterRef Regs α) :
    RO (PreSail.readReg r : SailM α) :=
  ro_of_run _ (fun s => PreSail.readReg_apply r s)

private theorem ro_isFeatureImplemented (f : Feature) : RO (IsFeatureImplemented f) :=
  ro_of_run _ (Exception.isFeatureImplemented_run f)

private theorem ro_haveEL (el : BitVec 2) : RO (HaveEL el) :=
  ro_of_run _ (Regime.haveEL_run el)

private theorem ro_el2Enabled : RO (EL2Enabled ()) := by
  intro s a t h
  rw [Regime.el2Enabled_run] at h
  cases h
  obtain ⟨hr, hm, he, _⟩ := Translate.Proof.el2Enabled_frame s
  exact ⟨hr, hm, he⟩

private theorem ro_xRead (x : BitVec 5) : RO (X_read (x.toNat : Int) 64) :=
  ro_of_run _ (LdstKit.xm_read x)

/-- One head-directed step of a read-only proof (`ev_jp` proves each `do` join point once). -/
local macro "ro_step" : tactic => `(tactic| repeat' first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine ro_bind ?_ (fun _ => ?_))
  | (ev_head ite; refine ro_ite _ ?_ ?_)
  | (ev_head dite; refine ro_dite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Functor.map; refine ro_map _ ?_)
  | (ev_head Pure.pure; exact ro_pure _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact ro_readRegP _)
  | (ev_head ArmFull.readReg; exact ro_readReg _)
  | (ev_head ArmFull.assert; exact ro_assert _ _)
  | (ev_head EStateM.throw; exact ro_throw _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ro_occ _)
  | (ev_head ArmFull.occLabel; exact ro_occLabel _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ro_chooseAt _ _)
  | (ev_head ArmFull.Functions.EL2Enabled; exact ro_el2Enabled)
  | (ev_head ArmFull.Functions.IsFeatureImplemented; exact ro_isFeatureImplemented _)
  | (ev_head ArmFull.Functions.HaveEL; exact ro_haveEL _)
  | (ev_head ArmFull.Functions.X_read; exact ro_xRead _)
  | (ev_head ArmFull.Functions.AArch64_SystemAccessTrap; exact ro_noOk (systemAccessTrap_noOk _ _))
  | ev_unfold_head)

/-- One head-directed step of a `ZS` proof. -/
local macro "zs_step" : tactic => `(tactic| repeat' first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine zs_bind_ro (by ro_step; done) (fun _ => ?_))
  | (ev_head ite; refine zs_ite _ ?_ ?_)
  | (ev_head Pure.pure; exact zs_pure _)
  | (ev_head ArmFull.Functions.AArch64_SystemAccessTrap; exact zs_noOk (systemAccessTrap_noOk _ _))
  | (ev_head ArmFull.Functions.AArch64_MemZero; exact memZero_zs _ ‹DataMemRelease _› _))

private theorem dcZvaOps_zs (s0 : State) (hrel : DataMemRelease s0) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (x : BitVec 5) :
    ZS s0 (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm (x.toNat : Int)) := by
  unfold DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc
  zs_step

/-! ## The call -/

public section

/-- **DC ZVA, ok path (CallEventsV1, decision 240).** Under `DataMemRelease`, a `DC ZVA` call that returns appends
events with no explicit data bytes: its zeroing writes have access type `DCZero`, and its translation reads are walk
reads. -/
theorem dcZva_bytes (x : BitVec 5) (s t : State) (hrel : DataMemRelease s)
    (h : (Call.userSys (.dcZva x)).run s = .ok () t) : EventsPrefix s t ∧ runBytes s t = [] := by
  have hc : AArch64_CheckSystemAccess 1#2 3#3 7#4 4#4 1#3 x 0#1 s = .ok () s :=
    SysTable.checkSystemAccess_off _ _ _ _ _ _ _ s hrel.ctrl.tmeOff
  change (AArch64_CheckSystemAccess 1#2 3#3 7#4 4#4 1#3 x 0#1 >>= fun _ =>
    execute_aarch64_instrs_system_sysops false 4 7 1 3 1 x.toNat) s = .ok () t at h
  have h' := bind_ok_val () h (fun a u hx => by rw [hc] at hx; cases hx; exact ⟨rfl, rfl⟩)
  have h'' : (ArmFull.readReg Register.PSTATE >>= fun ps =>
      DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc ps.EL 1#2 3#3 7#4 1#3 4#4 x.toNat : SailM Unit) s = .ok () t := h'
  obtain ⟨hp, hd⟩ := zs_bind_ro (s0 := s) (ro_readReg Register.PSTATE)
    (fun ps => dcZvaOps_zs s hrel ps.EL _ _ _ _ _ x) s () t rfl rfl h''
  exact ⟨hp, by rw [runBytes, hd]; rfl⟩

end

end IsaWitness.Std.Leak
