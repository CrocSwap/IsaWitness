/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.EventsPrefix
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.CycleExplicitV3Compat
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.WalkEventV3
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.gicAck_events
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.writeGic_events
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEvents.createAccDescGPR_events
@[expose] public noncomputable section
variable [IsaWitness.ModelIface.Step.StepFacts]
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
/-- Exact five event shapes emitted by `AArch64_TranslateAddress` under release walk controls:
a 4-byte GIC MMIO read at `GIC_BASE`, a TTW read, a TTW write, `translationStart`, or
`translationEnd`. -/
def WalkEventShape (e : Event) : Prop :=
  (∃ pa va ak tag, pa >>> 16 = GIC_BASE.toNat ∧ e = .memRead pa 4 va ak tag) ∨
  (∃ pa n va tag, e = .memRead pa n va (.AK_ttw ()) tag) ∨
  (∃ pa n va val tag, e = .memWrite pa n va (.AK_ttw ()) val tag) ∨
  (∃ tsi, e = .translationStart tsi) ∨
  (∃ ad, e = .translationEnd ad)

/-- Closure condition for an arbitrary event predicate `P : Event → Prop` to hold on every event
emitted by `AArch64_TranslateAddress` under release walk controls. -/
structure WalkEventPred (P : Event → Prop) : Prop where
  gicRead4 : ∀ pa va ak tag, pa >>> 16 = GIC_BASE.toNat → P (.memRead pa 4 va ak tag)
  ttwRead : ∀ pa n va tag, P (.memRead pa n va (.AK_ttw ()) tag)
  ttwWrite : ∀ pa n va val tag, P (.memWrite pa n va (.AK_ttw ()) val tag)
  translationStart : ∀ tsi, P (.translationStart tsi)
  translationEnd : ∀ ad, P (.translationEnd ad)

theorem WalkEventPred.of_shape {P : Event → Prop} (hP : WalkEventPred P) {e : Event}
    (he : WalkEventShape e) : P e := by
  rcases he with ⟨pa, va, ak, tag, hpa, rfl⟩ | ⟨pa, n, va, tag, rfl⟩ |
      ⟨pa, n, va, val, tag, rfl⟩ | ⟨tsi, rfl⟩ | ⟨ad, rfl⟩
  · exact hP.gicRead4 pa va ak tag hpa
  · exact hP.ttwRead pa n va tag
  · exact hP.ttwWrite pa n va val tag
  · exact hP.translationStart tsi
  · exact hP.translationEnd ad

theorem walkEventPred_V3 : WalkEventPred WalkEventV3 :=
  ⟨fun _ _ _ _ hpa => Or.inl hpa, fun _ _ _ _ => Or.inr rfl, fun _ _ _ _ _ => Or.inr rfl,
   fun _ => Or.inr rfl, fun _ => Or.inr rfl⟩

def WalkQuietV3 {α : Type} (m : SailM α) : Prop :=
  ∀ s a t, m s = .ok a t →
    EventsPrefix s t ∧ ∀ e ∈ eventDelta s t, WalkEventShape e

def ScopedWalkQuietV3 {α : Type} (scope : State → Prop) (m : SailM α) : Prop :=
  ∀ s res u, scope s → m s = .ok res u →
    EventsPrefix s u ∧ ∀ e ∈ eventDelta s u, WalkEventShape e

def ScopedWalkQuietV3E {ε α : Type} (scope : State → Prop) (m : SailME ε α) : Prop :=
  ScopedWalkQuietV3 scope (ExceptT.run m) ∧
  (∀ {s t : State} {r : Except (Sail.Error exception ⊕ ε) α}, scope s → ExceptT.run m s = .ok r t
      → scope t)

theorem accessKind_ttw (acc : AccessDescriptor) (h : acc.acctype = .AccessType_TTW) :
    AccessDescriptor_to_Access_kind acc = .AK_ttw () := by
  unfold AccessDescriptor_to_Access_kind
  rw [h]
private theorem bind_ok {α β : Type} {m : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (m >>= k) s = .ok b t) : ∃ a u, m s = .ok a u ∧ k a u = .ok b t := by
  simp only [Bind.bind, EStateM.bind] at h
  cases o : m s with
  | error e u => rw [o] at h; cases h
  | ok a u => rw [o] at h; exact ⟨a, u, rfl, h⟩

theorem newAccDesc_acctype (acctype : AccessType) (s : State) (acc : AccessDescriptor) (u : State)
    (h : NewAccDesc acctype s = .ok acc u) : acc.acctype = acctype := by
  unfold NewAccDesc at h
  obtain ⟨ad1, s1, _, h⟩ := bind_ok h
  obtain ⟨w0, s2, _, h⟩ := bind_ok h
  obtain ⟨w1, s3, _, h⟩ := bind_ok h
  obtain ⟨w2, s4, _, h⟩ := bind_ok h
  obtain ⟨w3, s5, _, h⟩ := bind_ok h
  simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  rcases h with ⟨rfl, _⟩
  rfl

theorem createAccDescS1TTW_acctype (tl : Bool) (vr : VARange) (accIn : AccessDescriptor)
    (s : State) (acc : AccessDescriptor) (u : State)
    (h : CreateAccDescS1TTW tl vr accIn s = .ok acc u) : acc.acctype = .AccessType_TTW := by
  unfold CreateAccDescS1TTW at h
  obtain ⟨ad1, s1, h1, h⟩ := bind_ok h
  have ha := newAccDesc_acctype .AccessType_TTW s ad1 s1 h1
  simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  rcases h with ⟨rfl, _⟩
  exact ha

theorem createAccDescTTEUpdate_acctype (accIn : AccessDescriptor)
    (s : State) (acc : AccessDescriptor) (u : State)
    (h : CreateAccDescTTEUpdate accIn s = .ok acc u) : acc.acctype = .AccessType_TTW := by
  unfold CreateAccDescTTEUpdate at h
  obtain ⟨ad1, s1, h1, h⟩ := bind_ok h
  have ha := newAccDesc_acctype .AccessType_TTW s ad1 s1 h1
  simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  rcases h with ⟨rfl, _⟩
  exact ha

theorem WalkQuietV3.pure {α : Type} (a : α) : WalkQuietV3 (Pure.pure a : SailM α) := by
  intro s b t h
  simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  rcases h with ⟨_, rfl⟩
  exact ⟨EventsPrefix.refl _, by simp [eventDelta]⟩

theorem WalkQuietV3.bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : WalkQuietV3 m) (hk : ∀ a, WalkQuietV3 (k a)) :
    WalkQuietV3 (m >>= k) := by
  intro s b t h
  simp only [Bind.bind, EStateM.bind] at h
  cases o : m s with
  | error e u => rw [o] at h; cases h
  | ok a u =>
    rw [o] at h
    obtain ⟨hp1, hne1⟩ := hm s a u o
    obtain ⟨hp2, hne2⟩ := hk a u b t h
    refine ⟨hp1.trans hp2, ?_⟩
    intro e he
    rw [hp1.eventDelta_append hp2, List.mem_append] at he
    rcases he with he | he
    · exact hne1 e he
    · exact hne2 e he

theorem WalkQuietV3.of_preserves_events {α : Type} {m : SailM α}
    (h : Preserves (fun s : State => s.events) m) : WalkQuietV3 m := by
  intro s a t hr
  have hev : t.events = s.events := by
    have := h s
    rw [hr] at this
    exact this
  refine ⟨EventsPrefix.of_append (δ := []) (by simp [hev]), ?_⟩
  simp [eventDelta, hev]

theorem WalkQuietV3.logEvent (e : Event) (h : WalkEventShape e) :
    WalkQuietV3 (PreSail.logEvent e : SailM Unit) := by
  intro s a t hr
  simp only [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    EStateM.Result.ok.injEq] at hr
  rcases hr with ⟨_, rfl⟩
  have ha : ({ s with events := s.events.push e } : State).events.toList = s.events.toList ++ [e]
      := by
    simp [Array.toList_push]
  refine ⟨EventsPrefix.of_append ha, ?_⟩
  rw [eventDelta_of_append ha]
  intro e' he'
  simp only [List.mem_singleton] at he'
  subst he'
  exact h
theorem gic_read_ram_walkQuietV3 (offset : BitVec 16) :
    WalkQuietV3 (gic_read_ram offset) := by
  intro s a t hr
  unfold gic_read_ram at hr
  simp only [Bind.bind, EStateM.bind] at hr
  cases o1 : CreateAccDescGPR MemOp.MemOp_LOAD false true false s with
  | error e u => rw [o1] at hr; cases hr
  | ok acc u1 =>
    rw [o1] at hr; dsimp only at hr
    have hev1 : u1.events = s.events := by
      have := createAccDescGPR_events MemOp.MemOp_LOAD false true false s
      rw [o1] at this; exact this
    let req := read_request acc none 4
      (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (GIC_BASE +++ offset) 56) 64)
      (Sail.BitVec.zeroExtend (GIC_BASE +++ offset) 56)
    cases o2 : ConcurrencyInterfaceV1.sail_mem_read req u1 with
    | error e u => rw [o2] at hr; cases hr
    | ok res u2 =>
      rw [o2] at hr; dsimp only at hr
      cases res with
      | Err f =>
        simp only [ArmFull.assert, PreSail.assert, Bool.false_eq_true, ↓reduceIte,
          EStateM.bind, throw] at hr
        cases hr
      | Ok bv =>
        simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hr
        rcases hr with ⟨_, rfl⟩
        obtain ⟨_, _, heq, _⟩ := read_request_ok req u1 u2 (Result.Ok bv) o2
        have hpa : req.pa.toNat >>> 16 = GIC_BASE.toNat := by
          have h1 : req.pa.toNat = (GIC_BASE +++ offset).toNat := by
            simp only [req, read_request, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (Nat.lt_trans (GIC_BASE +++ offset).isLt (by decide))
          rw [h1, BitVec.toNat_append, Nat.shiftRight_or_distrib, Nat.shiftLeft_shiftRight,
            Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt offset.isLt, Nat.or_zero]
        have ha : u2.events.toList = s.events.toList ++
            [Event.memRead req.pa.toNat 4 (req.va.map (·.toNat)) req.access_kind req.tag] := by
          rw [heq]; simp [afterRead, hev1, Array.toList_push]
        refine ⟨EventsPrefix.of_append ha, ?_⟩
        rw [eventDelta_of_append ha]
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inl ⟨_, _, _, _, hpa, rfl⟩

theorem readGic_walkQuietV3 (offset : BitVec 16) :
    WalkQuietV3 (__ReadGIC offset) := by
  unfold __ReadGIC
  split
  · exact WalkQuietV3.pure _
  · exact WalkQuietV3.pure _
  · exact WalkQuietV3.bind (gic_read_ram_walkQuietV3 0x1C04#16) fun _ =>
      gic_read_ram_walkQuietV3 0x1C04#16
  · exact WalkQuietV3.of_preserves_events (fun _ => rfl)
  · exact WalkQuietV3.bind (WalkQuietV3.of_preserves_events (gicAck_events ())) fun _ =>
      WalkQuietV3.pure _
  · exact WalkQuietV3.pure _
  · exact WalkQuietV3.pure _

theorem physMemRead_ttw_walkQuietV3 (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (httw : acc.acctype = .AccessType_TTW) :
    WalkQuietV3 (PhysMemRead ad n acc ti) := by
  rw [PhysMemRead.eq_def]
  dsimp only
  split
  · exact WalkQuietV3.bind (readGic_walkQuietV3 _) fun _ => WalkQuietV3.pure _
  · split
    · exact WalkQuietV3.pure _
    · refine WalkQuietV3.bind (m := PreSail.sail_mem_read (read_request acc ti n ad.vaddress
        ad.paddress.address)) ?_ (fun _ => WalkQuietV3.pure _)
      intro s res u o
      let req := read_request acc ti n ad.vaddress ad.paddress.address
      obtain ⟨_, _, heq, _⟩ := read_request_ok req s u res o
      have hak : req.access_kind = .AK_ttw () := accessKind_ttw acc httw
      have ha : u.events.toList = s.events.toList ++
          [Event.memRead req.pa.toNat n (req.va.map (·.toNat)) (.AK_ttw ()) req.tag] := by
        rw [heq, afterRead, hak]; simp [Array.toList_push]
      refine ⟨EventsPrefix.of_append ha, ?_⟩
      rw [eventDelta_of_append ha]
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)


theorem physMemWrite_ttw_walkQuietV3 (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (v : BitVec (8 * n)) (httw : acc.acctype = .AccessType_TTW) :
    WalkQuietV3 (PhysMemWrite ad n acc ti v) := by
  unfold PhysMemWrite
  dsimp only
  split
  · exact WalkQuietV3.bind (WalkQuietV3.of_preserves_events (writeGic_events _ _)) fun _ =>
      WalkQuietV3.pure _
  · split
    · exact WalkQuietV3.pure _
    · refine WalkQuietV3.bind (m := PreSail.sail_mem_write (write_request acc ti n ad.vaddress
        ad.paddress.address (Sail.BitVec.castWidth v))) ?_ (fun _ => WalkQuietV3.pure _)
      intro s res u o
      let req := write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v)
      have hrun := Mem.Store.sailMemWrite_run req (Sail.BitVec.castWidth v) rfl s
      rw [o] at hrun
      simp only [EStateM.Result.ok.injEq] at hrun
      rcases hrun with ⟨_, hu⟩
      have hak : req.access_kind = .AK_ttw () := accessKind_ttw acc httw
      have ha : u.events.toList =
          s.events.toList ++
            [Event.memWrite req.pa.toNat n (Option.map (fun x => x.toNat) req.va) (.AK_ttw ())
                req.value req.tag] := by
        rw [hu, hak]; simp [Array.toList_push]
      refine ⟨EventsPrefix.of_append ha, ?_⟩
      rw [eventDelta_of_append ha]
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))

theorem ScopedWalkQuietV3.of_walk {α : Type} {scope : State → Prop} {m : SailM α}
    (h : WalkQuietV3 m) : ScopedWalkQuietV3 scope m :=
  fun s res u _ hm => h s res u hm

theorem ScopedWalkQuietV3.of_preserves_events {α : Type} {scope : State → Prop} {m : SailM α}
    (h : Preserves eventsObs m) : ScopedWalkQuietV3 scope m :=
  ScopedWalkQuietV3.of_walk (WalkQuietV3.of_preserves_events h)

theorem ScopedWalkQuietV3.pure {α : Type} {scope : State → Prop} (a : α) :
    ScopedWalkQuietV3 scope (Pure.pure a : SailM α) :=
  ScopedWalkQuietV3.of_walk (WalkQuietV3.pure a)

theorem ScopedWalkQuietV3.bind {α β : Type} {scope : State → Prop} {m : SailM α} {k : α → SailM β}
    (hm : ScopedWalkQuietV3 scope m) (hkeep : ∀ {s t a}, scope s → m s = .ok a t → scope t)
    (hk : ∀ a, ScopedWalkQuietV3 scope (k a)) :
    ScopedWalkQuietV3 scope (m >>= k) := by
  intro s res u hs hrun
  simp only [Bind.bind, EStateM.bind] at hrun
  cases h1 : m s with
  | error e s1 => rw [h1] at hrun; cases hrun
  | ok a s1 =>
    rw [h1] at hrun
    have ⟨hp1, he1⟩ := hm s a s1 hs h1
    have hs1 : scope s1 := hkeep hs h1
    have ⟨hp2, he2⟩ := hk a s1 res u hs1 hrun
    refine ⟨hp1.trans hp2, ?_⟩
    rw [hp1.eventDelta_append hp2]
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact he1 e h
    · exact he2 e h

theorem ScopedWalkQuietV3.bindWhen {α β : Type} {scope : State → Prop} {m : SailM α} {k : α →
    SailM β}
    {reachable : α → Prop}
    (hproj : ∀ {s t : State} {a : α}, scope s → m s = .ok a t → reachable a ∧ scope t)
    (hm : ScopedWalkQuietV3 scope m)
    (hk : ∀ a, reachable a → ScopedWalkQuietV3 scope (k a)) :
    ScopedWalkQuietV3 scope (m >>= k) := by
  intro s res u hs hrun
  simp only [Bind.bind, EStateM.bind] at hrun
  cases h1 : m s with
  | error e s1 => rw [h1] at hrun; cases hrun
  | ok a s1 =>
    rw [h1] at hrun
    have ⟨hp1, he1⟩ := hm s a s1 hs h1
    have ⟨hr, hs1⟩ := hproj hs h1
    have ⟨hp2, he2⟩ := hk a hr s1 res u hs1 hrun
    refine ⟨hp1.trans hp2, ?_⟩
    rw [hp1.eventDelta_append hp2]
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact he1 e h
    · exact he2 e h

theorem ScopedWalkQuietV3.congr {α : Type} {scope : State → Prop} {m n : SailM α}
    (heq : ∀ s, scope s → m s = n s) (hn : ScopedWalkQuietV3 scope n) :
    ScopedWalkQuietV3 scope m := by
  intro s res u hs hm
  rw [heq s hs] at hm
  exact hn s res u hs hm

theorem ScopedWalkQuietV3.mono {α : Type} {s1 s2 : State → Prop} {m : SailM α}
    (himp : ∀ s, s1 s → s2 s) (hm : ScopedWalkQuietV3 s2 m) :
    ScopedWalkQuietV3 s1 m :=
  fun s res u hs hrun => hm s res u (himp s hs) hrun

theorem ScopedWalkQuietV3.ite {α : Type} {scope : State → Prop} (c : Prop) [Decidable c]
    {a b : SailM α} (ha : c → ScopedWalkQuietV3 scope a) (hb : ¬ c → ScopedWalkQuietV3 scope b) :
    ScopedWalkQuietV3 scope (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem ScopedWalkQuietV3.occLabel {scope : State → Prop} (site : Nat) :
    ScopedWalkQuietV3 scope (PreSail.occLabel site : SailM ChoiceLabel) :=
  ScopedWalkQuietV3.of_preserves_events (occLabel_events site)

theorem ScopedWalkQuietV3.assert {scope : State → Prop} (test : Bool) (msg : String) :
    ScopedWalkQuietV3 scope (ArmFull.assert test msg : SailM Unit) := by
  cases test
  · intro s res u _ h; cases h
  · exact ScopedWalkQuietV3.pure ()

open IsaWitness.Std.UserView.Decode.CacheWalk in
theorem fetchDescriptor_ttw_walkQuietV3 (ee : BitVec 1) (wa : AddressDescriptor)
    (acc : AccessDescriptor) (fault : FaultRecord) (n : Nat) (ti : TranslationInfo)
    (httw : acc.acctype = .AccessType_TTW) :
    ScopedWalkQuietV3 WalkOff (FetchDescriptor ee wa acc fault n ti) := by
  refine ScopedWalkQuietV3.congr (fetchOff_run ee wa acc fault n ti) ?_
  unfold fetchOff
  refine ScopedWalkQuietV3.bind (ScopedWalkQuietV3.assert _ _) (keepsAssert _ _) fun _ => ?_
  refine ScopedWalkQuietV3.bind (ScopedWalkQuietV3.occLabel _) (keepsOcc _) fun _ => ?_
  refine ScopedWalkQuietV3.bind (ScopedWalkQuietV3.occLabel _) (keepsOcc _) fun _ => ?_
  refine ScopedWalkQuietV3.bind
    (ScopedWalkQuietV3.of_walk (physMemRead_ttw_walkQuietV3 _ _ _ _ httw))
    (keepsRead _ _ _ _) fun _ => ?_
  exact ScopedWalkQuietV3.pure _

open IsaWitness.Std.UserView.Decode.CacheWalk in
theorem memSwap_ttw_walkQuietV3 {n : Nat} (f : FaultRecord) (old new : BitVec n)
    (ee : BitVec 1) (acc : AccessDescriptor) (ad : AddressDescriptor) (ti : TranslationInfo)
    (httw : acc.acctype = .AccessType_TTW) :
    ScopedWalkQuietV3 WalkOff (AArch64_MemSwapTableDesc f old new ee acc ad ti) := by
  refine ScopedWalkQuietV3.congr (swapOff_run f old new ee acc ad ti) ?_
  unfold swapOff
  refine ScopedWalkQuietV3.bind (ScopedWalkQuietV3.occLabel _) (keepsOcc _) fun _ => ?_
  refine ScopedWalkQuietV3.bind (ScopedWalkQuietV3.occLabel _) (keepsOcc _) fun _ => ?_
  refine ScopedWalkQuietV3.bind (ScopedWalkQuietV3.occLabel _) (keepsOcc _) fun _ => ?_
  refine ScopedWalkQuietV3.bind (ScopedWalkQuietV3.occLabel _) (keepsOcc _) fun _ => ?_
  refine ScopedWalkQuietV3.bind
    (ScopedWalkQuietV3.of_walk (physMemRead_ttw_walkQuietV3 _ _ _ _ httw))
    (keepsRead _ _ _ _) fun _ => ?_
  apply ScopedWalkQuietV3.ite
  · intro _
    refine ScopedWalkQuietV3.bind
      (ScopedWalkQuietV3.of_walk (physMemWrite_ttw_walkQuietV3 _ _ _ _ _ httw))
      (keepsWrite _ _ _ _ _) fun _ => ?_
    exact ScopedWalkQuietV3.pure _
  · intro _
    exact ScopedWalkQuietV3.pure _


theorem wv3E_run {α : Type} {scope : State → Prop} {m : SailME α α}
    (h : ScopedWalkQuietV3E scope m) : ScopedWalkQuietV3 scope (ArmFull.SailME.run m) := by
  intro s res u hs hrun
  simp only [ArmFull.SailME.run, PreSail.PreSailME.run, Bind.bind, EStateM.bind] at hrun
  cases ho : ExceptT.run m s with
  | error e u0 => rw [ho] at hrun; cases hrun
  | ok r u0 =>
    rw [ho] at hrun; dsimp only at hrun
    cases r with
    | error e =>
      cases e with
      | inl ex =>
        simp only [MonadExcept.throw] at hrun
        cases hrun
      | inr a =>
        simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hrun
        rcases hrun with ⟨_, rfl⟩
        exact h.1 s (.error (.inr a)) u0 hs ho
    | ok a =>
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hrun
      rcases hrun with ⟨_, rfl⟩
      exact h.1 s (.ok a) u0 hs ho

theorem wv3E_pure {ε α : Type} {scope : State → Prop} (a : α) :
    ScopedWalkQuietV3E (ε := ε) scope (Pure.pure a) :=
  ⟨ScopedWalkQuietV3.pure (Except.ok a), fun hs h => by cases h; exact hs⟩

theorem wv3E_early {ε α : Type} {scope : State → Prop} (e : ε) :
    ScopedWalkQuietV3E (α := α) scope (ArmFull.SailME.throw e) :=
  ⟨ScopedWalkQuietV3.pure (Except.error (Sum.inr e)), fun hs h => by cases h; exact hs⟩

theorem wv3E_lift {ε α : Type} {scope : State → Prop} {m : SailM α}
    (hm : ScopedWalkQuietV3 scope m)
    (hkeep : ∀ {s t a}, scope s → m s = .ok a t → scope t) :
    ScopedWalkQuietV3E (ε := ε) scope (liftM m) := by
  refine ⟨fun s res u hs h => ?_, fun {s t r} hs h => ?_⟩
  · simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
      Functor.map, EStateM.map] at h
    cases o : m s with
    | error e u0 => rw [o] at h; cases h
    | ok a u0 => rw [o] at h; cases h; exact hm s a u hs o
  · simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
      Functor.map, EStateM.map] at h
    cases o : m s with
    | error e u0 => rw [o] at h; cases h
    | ok a u0 => rw [o] at h; cases h; exact hkeep hs o

theorem wv3E_bind {ε α β : Type} {scope : State → Prop} {m : SailME ε α} {k : α → SailME ε β}
    (hm : ScopedWalkQuietV3E scope m) (hk : ∀ a, ScopedWalkQuietV3E scope (k a)) :
    ScopedWalkQuietV3E scope (m >>= k) := by
  have eq : ExceptT.run (m >>= k) =
      (ExceptT.run m >>= fun r : Except (Sail.Error exception ⊕ ε) α =>
        match r with
        | .error e => pure (.error e)
        | .ok a => ExceptT.run (k a)) := by
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk]
    congr 1; funext r; cases r <;> rfl
  refine ⟨fun s res u hs h => ?_, fun {s t r} hs h => ?_⟩
  · rw [eq] at h
    obtain ⟨r0, s1, o, h⟩ := bind_ok h
    cases r0 with
    | error e =>
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact hm.1 s (.error e) s1 hs o
    | ok a =>
      have ⟨hp1, he1⟩ := hm.1 s (.ok a) s1 hs o
      have hs1 := hm.2 hs o
      have ⟨hp2, he2⟩ := (hk a).1 s1 res u hs1 h
      refine ⟨hp1.trans hp2, ?_⟩
      rw [hp1.eventDelta_append hp2]
      intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact he1 ev h1
      · exact he2 ev h2
  · rw [eq] at h
    obtain ⟨r0, s1, o, h⟩ := bind_ok h
    cases r0 with
    | error e =>
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact hm.2 hs o
    | ok a => exact (hk a).2 (hm.2 hs o) h

theorem wv3E_bindWhen {ε α β : Type} {scope : State → Prop} {m : SailME ε α} {k : α → SailME ε β}
    {reachable : α → Prop}
    (hproj : ∀ {s t : State} {a : α}, scope s → ExceptT.run m s = .ok (Except.ok a) t → reachable a)
    (hm : ScopedWalkQuietV3E scope m) (hk : ∀ a, reachable a → ScopedWalkQuietV3E scope (k a)) :
    ScopedWalkQuietV3E scope (m >>= k) := by
  have eq : ExceptT.run (m >>= k) =
      (ExceptT.run m >>= fun r : Except (Sail.Error exception ⊕ ε) α =>
        match r with
        | .error e => pure (.error e)
        | .ok a => ExceptT.run (k a)) := by
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk]
    congr 1; funext r; cases r <;> rfl
  refine ⟨fun s res u hs h => ?_, fun {s t r} hs h => ?_⟩
  · rw [eq] at h
    obtain ⟨r0, s1, o, h⟩ := bind_ok h
    cases r0 with
    | error e =>
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact hm.1 s (.error e) s1 hs o
    | ok a =>
      have ⟨hp1, he1⟩ := hm.1 s (.ok a) s1 hs o
      have hs1 := hm.2 hs o
      have hr := hproj hs o
      have ⟨hp2, he2⟩ := (hk a hr).1 s1 res u hs1 h
      refine ⟨hp1.trans hp2, ?_⟩
      rw [hp1.eventDelta_append hp2]
      intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact he1 ev h1
      · exact he2 ev h2
  · rw [eq] at h
    obtain ⟨r0, s1, o, h⟩ := bind_ok h
    cases r0 with
    | error e =>
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact hm.2 hs o
    | ok a => exact (hk a (hproj hs o)).2 (hm.2 hs o) h

theorem wv3E_map {ε α β : Type} {scope : State → Prop} (f : α → β) {m : SailME ε α}
    (hm : ScopedWalkQuietV3E scope m) : ScopedWalkQuietV3E scope (f <$> m) := by
  have eq : ExceptT.run (f <$> m : SailME ε β) =
      (ExceptT.run m >>= fun r : Except (Sail.Error exception ⊕ ε) α => pure (r.map f)) := by
    simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk]
    congr 1; funext r; cases r <;> rfl
  refine ⟨?_, ?_⟩
  · rw [eq]
    exact ScopedWalkQuietV3.bind hm.1 hm.2 (fun r => ScopedWalkQuietV3.pure (r.map f))
  · intro s t r hs h
    rw [eq] at h
    obtain ⟨r0, s1, h1, h2⟩ := bind_ok h
    cases h2
    exact hm.2 hs h1

theorem wv3E_ite {ε α : Type} {scope : State → Prop} (c : Prop) [Decidable c]
    {a b : SailME ε α} (ha : c → ScopedWalkQuietV3E scope a)
    (hb : ¬ c → ScopedWalkQuietV3E scope b) :
    ScopedWalkQuietV3E scope (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem wv3E_congr {ε α : Type} {scope : State → Prop} {m n : SailME ε α}
    (heq : ∀ s, scope s → ExceptT.run m s = ExceptT.run n s) (hn : ScopedWalkQuietV3E scope n) :
    ScopedWalkQuietV3E scope m :=
  ⟨fun s res u hs h => by rw [heq s hs] at h; exact hn.1 s res u hs h,
   fun hs h => by rw [heq _ hs] at h; exact hn.2 hs h⟩

theorem wv3E_until {ε α : Type} {scope : State → Prop}
    (fuel : Nat) (cond : α → SailME ε Bool) (body : α → SailME ε α)
    (hc : ∀ a, ScopedWalkQuietV3E scope (cond a))
    (hb : ∀ a, ScopedWalkQuietV3E scope (body a))
    (init : α) :
    ScopedWalkQuietV3E scope (sailUntilFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero =>
    simp only [sailUntilFuelM]
    refine ⟨fun s res u _ h => ?_, fun _ h => ?_⟩
    · simp only [monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
        Functor.map, EStateM.map] at h
      cases h
    · simp only [monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run,
        Functor.map, EStateM.map] at h
      cases h
  | succ n ih =>
    simp only [sailUntilFuelM]
    refine wv3E_bind (hb init) fun next => wv3E_bind (hc next) fun done => ?_
    cases done
    · exact ih next
    · exact wv3E_pure next

theorem wv3_readReg {α : Type} {scope : State → Prop} (reg : RegisterRef Regs α) :
    ScopedWalkQuietV3 scope (ArmFull.readReg reg : SailM α) := by
  intro s res u _ h
  simp only [ArmFull.readReg, PreSail.readReg, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, Bind.bind] at h
  cases h
  exact ⟨EventsPrefix.refl _, fun _ he => by simp [eventDelta] at he⟩

theorem wv3_unknownBool {scope : State → Prop} (label : ChoiceLabel) :
    ScopedWalkQuietV3 scope (ArmFull.undefined_bool_at label () : SailM Bool) := by
  intro s res u _ h
  simp only [ArmFull.undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
        at h
  cases h
  exact ⟨EventsPrefix.refl _, fun _ he => by simp [eventDelta] at he⟩

theorem wv3_unknownVec {scope : State → Prop} (label : ChoiceLabel) (n : Nat) :
    ScopedWalkQuietV3 scope (ArmFull.undefined_bitvector_at label n : SailM (BitVec n)) := by
  intro s res u _ h
  simp only [ArmFull.undefined_bitvector_at, PreSail.undefined_bitvector_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
        at h
  cases h
  exact ⟨EventsPrefix.refl _, fun _ he => by simp [eventDelta] at he⟩

theorem wv3_startTranslation {scope : State → Prop} (tsi : TranslationStartInfo) :
    ScopedWalkQuietV3 scope (start_translation tsi) := by
  unfold start_translation
  exact ScopedWalkQuietV3.of_walk
    (WalkQuietV3.logEvent _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨tsi, rfl⟩)))))

theorem wv3_endTranslation {scope : State → Prop} (ad : AddressDescriptor) :
    ScopedWalkQuietV3 scope (end_translation ad) := by
  unfold end_translation
  exact ScopedWalkQuietV3.of_walk
    (WalkQuietV3.logEvent _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨ad, rfl⟩)))))


end IsaWitness.Std.Leak
end
