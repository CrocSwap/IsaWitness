/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCalls
public import IsaWitness.Std.Model.Closure.Core
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCalls
import all IsaWitness.Std.Model.Closure.Core

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysWalkAux`

Proves `AuxMemDom` (preservation of auxiliary fields `cycleCount`/`sailOutput`, append-only
events, memory-domain synchronization via `.memWrite` events, and GIC byte-range containment)
for `AArch64_TranslateAddress`, and assembles `translateAddress_lowEq_sys`, which lifts
`walkLeak_of_releaseControls` directly to `LowEq D` preservation without extra domain
hypotheses.
-/

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

/-- Two states agree on the GIC MMIO byte window (the 64 KiB `GIC_BASE` page plus the 3-byte
unaligned spill bound for `< 4`-byte reads starting inside `GIC_BASE`). -/
def PublicGicMmio (s1 s2 : State) : Prop :=
  ∀ pa, (GIC_BASE.toNat <<< 16) ≤ pa → pa < ((GIC_BASE.toNat + 1) <<< 16) + 3 →
    s1.mem.get? pa = s2.mem.get? pa

private def gicReadOk (e : Event) : Prop :=
  match e with
  | .memRead pa n _ _ _ =>
    pa >>> 16 = GIC_BASE.toNat →
      ∀ i < n, (GIC_BASE.toNat <<< 16) ≤ pa + i ∧ pa + i < ((GIC_BASE.toNat + 1) <<< 16) + 3
  | _ => True

/-- Auxiliary-field, memory-domain, and GIC-read-range invariant for `SailM` actions. -/
@[irreducible] def AuxMemDom {α : Type} (action : SailM α) : Prop :=
  ∀ s,
    let t := resultState (action s)
    t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput ∧
    (∃ delta, t.events.toList = s.events.toList ++ delta) ∧
    (∀ pa, (s.mem.get? pa).isSome → (t.mem.get? pa).isSome) ∧
    (∀ pa, t.mem.get? pa = s.mem.get? pa ∨ pa ∈ (eventDelta s t).flatMap writeBytes) ∧
    (∀ pa, pa ∈ (eventDelta s t).flatMap writeBytes → (t.mem.get? pa).isSome) ∧
    (∀ e ∈ eventDelta s t, gicReadOk e)

private theorem am_of_state_eq {α : Type} (action : SailM α)
    (h : ∀ s,
      (resultState (action s)).cycleCount = s.cycleCount ∧
      (resultState (action s)).sailOutput = s.sailOutput ∧
      (resultState (action s)).events = s.events ∧
      (resultState (action s)).mem = s.mem) :
    AuxMemDom action := by
  unfold AuxMemDom
  intro s
  obtain ⟨h2, h3, h4, h5⟩ := h s
  have hed : eventDelta s (resultState (action s)) = [] := by simp [eventDelta, h4]
  refine ⟨h2, h3, ⟨[], by simp [h4]⟩, fun pa hp => by rw [h5]; exact hp,
    fun pa => .inl (by rw [h5]), fun pa hp => (by rw [hed] at hp; cases hp),
    fun e he => (by rw [hed] at he; cases he)⟩

private theorem am_pure {α : Type} (a : α) : AuxMemDom (pure a : SailM α) :=
  am_of_state_eq _ fun _ => ⟨rfl, rfl, rfl, rfl⟩

private theorem am_throw {α : Type} (e : Sail.Error ArmFull.exception) :
    AuxMemDom (EStateM.throw e : SailM α) :=
  am_of_state_eq _ fun _ => ⟨rfl, rfl, rfl, rfl⟩

private theorem am_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) :
    AuxMemDom (readReg r : SailM α) :=
  am_of_state_eq _ fun _ => ⟨rfl, rfl, rfl, rfl⟩

private theorem am_writeReg {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) :
    AuxMemDom (writeReg r v : SailM PUnit) :=
  am_of_state_eq _ fun _ => ⟨rfl, rfl, rfl, rfl⟩

private theorem am_occ (n : Nat) : AuxMemDom (occLabel n : SailM ChoiceLabel) :=
  am_of_state_eq _ fun _ => ⟨rfl, rfl, rfl, rfl⟩

private theorem am_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    AuxMemDom (PreSail.chooseAt q l : SailM q.reflect) :=
  am_of_state_eq _ fun _ => ⟨rfl, rfl, rfl, rfl⟩

private theorem am_choose (q : Sail.Primitive) :
    AuxMemDom (PreSail.choose q : SailM q.reflect) :=
  am_of_state_eq _ fun _ => ⟨rfl, rfl, rfl, rfl⟩

private theorem am_bind {α β : Type} (p : SailM α) (f : α → SailM β)
    (hp : AuxMemDom p) (hf : ∀ a, AuxMemDom (f a)) : AuxMemDom (p >>= f) := by
  unfold AuxMemDom at hp hf ⊢
  intro s
  simp only [Bind.bind, EStateM.bind]
  cases h : p s with
  | error e u =>
    have h1 := hp s; rw [h] at h1; simpa [resultState] using h1
  | ok a u =>
    have h1 := hp s; rw [h] at h1; dsimp only [resultState] at h1
    obtain ⟨c1, o1, ⟨d1, ev1⟩, mono1, chg1, wb1, gic1⟩ := h1
    have h2 := hf a u; dsimp only at h2
    obtain ⟨c2, o2, ⟨d2, ev2⟩, mono2, chg2, wb2, gic2⟩ := h2
    dsimp only
    let v := resultState (f a u)
    have ev12 : v.events.toList = s.events.toList ++ (d1 ++ d2) := by
      change (resultState (f a u)).events.toList = _; rw [ev2, ev1, List.append_assoc]
    have hd1 : eventDelta s u = d1 := eventDelta_of_append ev1
    have hd2 : eventDelta u v = d2 := eventDelta_of_append ev2
    have hd12 : eventDelta s v = d1 ++ d2 := eventDelta_of_append ev12
    refine ⟨c2.trans c1, o2.trans o1, ⟨d1 ++ d2, ev12⟩,
      fun pa hpa => mono2 pa (mono1 pa hpa), ?_, ?_, ?_⟩
    · intro pa
      rcases chg2 pa with hEq2 | hMem2
      · rcases chg1 pa with hEq1 | hMem1
        · exact .inl (hEq2.trans hEq1)
        · right; change pa ∈ (eventDelta s v).flatMap writeBytes
          rw [hd12, List.flatMap_append]; rw [hd1] at hMem1
          exact List.mem_append_left _ hMem1
      · right; change pa ∈ (eventDelta s v).flatMap writeBytes
        rw [hd12, List.flatMap_append]; rw [hd2] at hMem2
        exact List.mem_append_right _ hMem2
    · intro pa hpa
      change pa ∈ (eventDelta s v).flatMap writeBytes at hpa
      rw [hd12, List.flatMap_append, List.mem_append] at hpa
      rcases hpa with hpa | hpa
      · rw [← hd1] at hpa; exact mono2 pa (wb1 pa hpa)
      · rw [← hd2] at hpa; exact wb2 pa hpa
    · intro e he
      change e ∈ eventDelta s v at he
      rw [hd12, List.mem_append] at he
      rcases he with he | he
      · rw [← hd1] at he; exact gic1 e he
      · rw [← hd2] at he; exact gic2 e he

private theorem am_tryCatch {α : Type} (p : SailM α) (h : Sail.Error ArmFull.exception → SailM α)
    (hp : AuxMemDom p) (hh : ∀ e, AuxMemDom (h e)) : AuxMemDom (EStateM.tryCatch p h) := by
  unfold AuxMemDom at hp hh ⊢
  intro s
  simp only [EStateM.tryCatch]
  cases hr : p s with
  | ok a u => have h1 := hp s; rw [hr] at h1; simpa [resultState] using h1
  | error e u =>
    have h1 := hp s; rw [hr] at h1; dsimp only [resultState] at h1
    obtain ⟨c1, o1, ⟨d1, ev1⟩, mono1, chg1, wb1, gic1⟩ := h1
    have h2 := hh e u; dsimp only at h2
    obtain ⟨c2, o2, ⟨d2, ev2⟩, mono2, chg2, wb2, gic2⟩ := h2
    dsimp only
    let v := resultState (h e u)
    have ev12 : v.events.toList = s.events.toList ++ (d1 ++ d2) := by
      change (resultState (h e u)).events.toList = _; rw [ev2, ev1, List.append_assoc]
    have hd1 : eventDelta s u = d1 := eventDelta_of_append ev1
    have hd2 : eventDelta u v = d2 := eventDelta_of_append ev2
    have hd12 : eventDelta s v = d1 ++ d2 := eventDelta_of_append ev12
    refine ⟨c2.trans c1, o2.trans o1, ⟨d1 ++ d2, ev12⟩,
      fun pa hpa => mono2 pa (mono1 pa hpa), ?_, ?_, ?_⟩
    · intro pa
      rcases chg2 pa with hEq2 | hMem2
      · rcases chg1 pa with hEq1 | hMem1
        · exact .inl (hEq2.trans hEq1)
        · right; change pa ∈ (eventDelta s v).flatMap writeBytes
          rw [hd12, List.flatMap_append]; rw [hd1] at hMem1
          exact List.mem_append_left _ hMem1
      · right; change pa ∈ (eventDelta s v).flatMap writeBytes
        rw [hd12, List.flatMap_append]; rw [hd2] at hMem2
        exact List.mem_append_right _ hMem2
    · intro pa hpa
      change pa ∈ (eventDelta s v).flatMap writeBytes at hpa
      rw [hd12, List.flatMap_append, List.mem_append] at hpa
      rcases hpa with hpa | hpa
      · rw [← hd1] at hpa; exact mono2 pa (wb1 pa hpa)
      · rw [← hd2] at hpa; exact wb2 pa hpa
    · intro ev hev
      change ev ∈ eventDelta s v at hev
      rw [hd12, List.mem_append] at hev
      rcases hev with hev | hev
      · rw [← hd1] at hev; exact gic1 ev hev
      · rw [← hd2] at hev; exact gic2 ev hev

private theorem am_logEvent (e : Event) (hwb : writeBytes e = []) (hgic : gicReadOk e) :
    AuxMemDom (PreSail.logEvent e : SailM Unit) := by
  unfold AuxMemDom
  intro s
  have hev : (resultState (PreSail.logEvent e s)).events.toList = s.events.toList ++ [e] := by
    simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      resultState, Array.toList_push]
  have hd : eventDelta s (resultState (PreSail.logEvent e s)) = [e] := eventDelta_of_append hev
  refine ⟨rfl, rfl, ⟨[e], hev⟩, fun _ h => h, fun _ => .inl rfl, ?_, ?_⟩
  · intro pa hpa; rw [hd, List.flatMap_cons, List.flatMap_nil, List.append_nil, hwb] at hpa; cases hpa
  · intro ev hev'; rw [hd, List.mem_singleton] at hev'; subst hev'; exact hgic

private theorem am_readByte (address : Nat) :
    AuxMemDom (PreSail.readByte address : SailM (BitVec 8)) := by
  apply am_of_state_eq
  intro s
  unfold PreSail.readByte
  simp only [Bind.bind, EStateM.bind, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get]
  cases s.mem.get? address <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem am_readBytes (size : Nat) (address : Nat) :
    AuxMemDom (PreSail.readBytes size address : SailM _) := by
  induction size generalizing address with
  | zero => exact am_pure _
  | succ n ih =>
    cases n with
    | zero =>
      unfold PreSail.readBytes
      exact am_bind _ _ (am_readByte address) fun _ => am_pure _
    | succ m =>
      unfold PreSail.readBytes
      exact am_bind _ _ (am_readByte address) fun _ =>
        am_bind _ _ (ih (address + 1)) fun _ => am_pure _

private theorem am_memRead_of {n vasize pa_size : Nat} {ts : Type}
    (r : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (hgic : r.pa.toNat >>> 16 = GIC_BASE.toNat →
      ∀ i < n, (GIC_BASE.toNat <<< 16) ≤ r.pa.toNat + i ∧
        r.pa.toNat + i < ((GIC_BASE.toNat + 1) <<< 16) + 3) :
    AuxMemDom (PreSail.sail_mem_read r : SailM _) := by
  unfold PreSail.sail_mem_read
  exact am_bind _ _ (am_logEvent _ rfl hgic) fun _ =>
    am_bind _ _ (am_readBytes _ _) fun _ => am_pure _

private theorem writeList_effect (updates : List (Nat × BitVec 8)) (s : State) :
    ∃ t, (List.forM updates (fun p => PreSail.writeByte p.1 p.2) : SailM PUnit) s = .ok () t ∧
      t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput ∧
      t.events = s.events ∧
      (∀ pa, (s.mem.get? pa).isSome → (t.mem.get? pa).isSome) ∧
      (∀ pa, t.mem.get? pa = s.mem.get? pa ∨ pa ∈ updates.map Prod.fst) ∧
      (∀ pa, pa ∈ updates.map Prod.fst → (t.mem.get? pa).isSome) := by
  induction updates generalizing s with
  | nil =>
    exact ⟨s, rfl, rfl, rfl, rfl, fun _ h => h, fun _ => .inl rfl, fun _ h => nomatch h⟩
  | cons u us ih =>
    have hstep : (PreSail.writeByte u.1 u.2 : SailM PUnit) s = .ok () { s with mem := s.mem.insert u.1 u.2 } := rfl
    obtain ⟨t, ht, h2, h3, h4, hmono, hchg, hdom⟩ := ih { s with mem := s.mem.insert u.1 u.2 }
    refine ⟨t, ?_, h2, h3, h4, ?_, ?_, ?_⟩
    · change (match (PreSail.writeByte u.1 u.2 : SailM PUnit) s with
        | .ok _ s' => (List.forM us (fun p => PreSail.writeByte p.1 p.2) : SailM PUnit) s'
        | .error e s' => .error e s') = _
      rw [hstep]; exact ht
    · intro pa hpa
      apply hmono pa
      by_cases heq : pa = u.1
      · subst heq; simp [Std.ExtHashMap.get?_eq_getElem?]
      · simpa [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq, Ne.symm heq] using hpa
    · intro pa
      rcases hchg pa with heq | hmem
      · by_cases hpu : pa = u.1
        · exact .inr (by simp [hpu])
        · left; rw [heq]
          simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq, Ne.symm hpu]
      · exact .inr (List.mem_cons_of_mem _ hmem)
    · intro pa hpa
      simp only [List.map_cons, List.mem_cons] at hpa
      rcases hpa with rfl | hmem
      · apply hmono u.1; simp [Std.ExtHashMap.get?_eq_getElem?]
      · exact hdom pa hmem

private theorem map_fst_ofFn_range (base n : Nat) (f : Fin n → BitVec 8) :
    (List.ofFn fun i : Fin n => (base + i.val, f i)).map Prod.fst = List.range' base n := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

private theorem am_memWrite_some {n vasize pa_size : Nat} {ts : Type}
    (r : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (v : BitVec (8 * n)) (hv : r.value = some v) :
    AuxMemDom (PreSail.sail_mem_write r : SailM _) := by
  unfold AuxMemDom
  intro s
  let e := Event.memWrite r.pa.toNat n (r.va.map BitVec.toNat) r.access_kind (some v) r.tag
  let s1 : State := { s with events := s.events.push e }
  let updates := List.ofFn fun i : Fin n => (r.pa.toNat + i.val, BitVec.extractLsb' (8 * i.val) 8 v)
  obtain ⟨t, ht, h2, h3, h4, hmono, hchg, hdom⟩ := writeList_effect updates s1
  have hmap : updates.map Prod.fst = List.range' r.pa.toNat n :=
    map_fst_ofFn_range r.pa.toNat n (fun i => BitVec.extractLsb' (8 * i.val) 8 v)
  have hwbRun : (PreSail.writeBytes r.pa.toNat v : SailM Bool) s1 = .ok true t := by
    unfold PreSail.writeBytes
    simp only [Bind.bind, EStateM.bind]
    have ht' : (List.ofFn fun i : Fin n => (r.pa.toNat + i.val, BitVec.extractLsb' (8 * i.val) 8 v)).forM
        (fun x => PreSail.writeByte x.1 x.2) s1 = .ok () t := ht
    rw [ht']
    rfl
  have hrun : (PreSail.sail_mem_write r : SailM (Result (Option Bool) Fault)) s = .ok (Result.Ok (some true)) t := by
    unfold PreSail.sail_mem_write
    simp only [Bind.bind, EStateM.bind, hv]
    have hlog : (PreSail.logEvent e : SailM Unit) s = .ok () s1 := rfl
    change (match (PreSail.logEvent e : SailM Unit) s with
      | .ok _ s' => (PreSail.writeBytes r.pa.toNat v >>= fun b => pure (Result.Ok (some b)) : SailM _) s'
      | .error er s' => .error er s') = _
    rw [hlog]
    simp only [Bind.bind, EStateM.bind, hwbRun]
    rfl
  dsimp only
  rw [hrun]
  dsimp only [resultState]
  have hev : t.events.toList = s.events.toList ++ [e] := by
    rw [h4]; simp [s1, Array.toList_push]
  have hd : eventDelta s t = [e] := eventDelta_of_append hev
  have hwb : (eventDelta s t).flatMap writeBytes = List.range' r.pa.toNat n := by
    simp [hd, e, writeBytes]
  refine ⟨h2, h3, ⟨[e], hev⟩, hmono, ?_, ?_, ?_⟩
  · intro pa; rw [hwb, ← hmap]; exact hchg pa
  · intro pa; rw [hwb, ← hmap]; exact hdom pa
  · intro ev hev'; rw [hd, List.mem_singleton] at hev'; subst hev'; trivial

private theorem am_memWrite_writeRequest (accdesc : AccessDescriptor) (ti : Option TranslationInfo)
    (size : Nat) (va : BitVec 64) (pa : BitVec 56) (value : BitVec (8 * size)) :
    AuxMemDom (PreSail.sail_mem_write (write_request accdesc ti size va pa value) : SailM _) :=
  am_memWrite_some (write_request accdesc ti size va pa value) value rfl

private theorem am_ite {α : Type} (c : Prop) {inst : Decidable c} (p q : SailM α)
    (hp : AuxMemDom p) (hq : AuxMemDom q) : AuxMemDom (@ite _ c inst p q) := by
  by_cases hc : c <;> simp [hc, hp, hq]

private theorem am_dite {α : Type} (c : Prop) {inst : Decidable c} (p : c → SailM α) (q : ¬ c → SailM α)
    (hp : ∀ h, AuxMemDom (p h)) (hq : ∀ h, AuxMemDom (q h)) : AuxMemDom (@dite _ c inst p q) := by
  by_cases hc : c <;> simp [hc, hp, hq]

private theorem am_map {α β : Type} (f : α → β) (p : SailM α) (hp : AuxMemDom p) :
    AuxMemDom (f <$> p) := am_bind p (fun a => pure (f a)) hp (fun _ => am_pure _)

private theorem am_sailTryCatch {α : Type} (p : SailM α) (h : ArmFull.exception → SailM α)
    (hp : AuxMemDom p) (hh : ∀ u, AuxMemDom (h u)) : AuxMemDom (PreSail.sailTryCatch p h) := by
  unfold PreSail.sailTryCatch
  exact am_tryCatch _ _ hp (fun e => by cases e <;> first | exact hh _ | exact am_throw _)

private theorem am_armTryCatch {α : Type} (p : SailM α) (h : ArmFull.exception → SailM α)
    (hp : AuxMemDom p) (hh : ∀ u, AuxMemDom (h u)) : AuxMemDom (ArmFull.sailTryCatch p h) :=
  am_sailTryCatch p h hp hh

private theorem am_assert (b : Bool) (msg : String) : AuxMemDom (PreSail.assert b msg : SailM Unit) := by
  unfold PreSail.assert
  cases b
  · exact am_throw _
  · exact am_pure _

private theorem am_pick {α : Type} (l : ChoiceLabel) (xs : List α) :
    AuxMemDom (PreSail.internal_pick_at l xs : SailM α) := by
  cases xs with
  | nil => exact am_throw _
  | cons a rest =>
    show AuxMemDom (PreSail.chooseAt (.fin rest.length) l >>= fun idx => pure ((a :: rest).get idx))
    exact am_bind _ _ (am_chooseAt _ _) fun _ => am_pure _

private theorem am_range (l : ChoiceLabel) (lo hi : Int) :
    AuxMemDom (PreSail.undefined_range_at l lo hi : SailM Int) := by
  unfold PreSail.undefined_range_at
  refine am_ite _ _ _ ?_ (am_throw _)
  exact am_bind _ _ (am_chooseAt _ _) fun _ => am_pure _

private theorem am_bindE {ε α β : Type} (x : ExceptT ε SailM α) (f : α → ExceptT ε SailM β)
    (hx : AuxMemDom (ExceptT.run x)) (hf : ∀ a, AuxMemDom (ExceptT.run (f a))) :
    AuxMemDom (ExceptT.run (x >>= f)) := by
  show AuxMemDom (x.run >>= ExceptT.bindCont f)
  refine am_bind _ _ hx fun r => ?_
  cases r with
  | error e => exact am_pure (Except.error e)
  | ok a => exact hf a

private theorem am_pureE {ε α : Type} (a : α) : AuxMemDom (ExceptT.run (pure a : ExceptT ε SailM α)) :=
  am_pure (Except.ok a)

private theorem am_throwE {ε α : Type} (e : ε) : AuxMemDom (ExceptT.run (throw e : ExceptT ε SailM α)) :=
  am_pure (Except.error e)

private theorem am_liftE {ε α : Type} (m : SailM α) (hm : AuxMemDom m) :
    AuxMemDom (ExceptT.run (ExceptT.lift m : ExceptT ε SailM α)) :=
  am_bind m (fun a => pure (Except.ok a)) hm (fun _ => am_pure _)

private theorem am_monadLiftE {ε α : Type} (m : SailM α) (hm : AuxMemDom m) :
    AuxMemDom (ExceptT.run (MonadLift.monadLift m : ExceptT ε SailM α)) :=
  am_liftE m hm

private theorem am_monadLiftTE {ε α : Type} (m : SailM α) (hm : AuxMemDom m) :
    AuxMemDom (ExceptT.run (MonadLiftT.monadLift m : ExceptT ε SailM α)) :=
  am_liftE m hm

private theorem am_mapE {ε α β : Type} (f : α → β) (x : ExceptT ε SailM α)
    (hx : AuxMemDom (ExceptT.run x)) : AuxMemDom (ExceptT.run (f <$> x)) :=
  am_bindE x (fun a => pure (f a)) hx (fun _ => am_pureE _)

private theorem am_monadLiftId {α : Type} (m : SailM α) (hm : AuxMemDom m) :
    AuxMemDom (MonadLiftT.monadLift m : SailM α) := hm

private theorem am_transStart (tsi : TranslationStartInfo) :
    AuxMemDom (ConcurrencyInterfaceV1.sail_translation_start tsi : SailM Unit) :=
  am_logEvent _ rfl trivial

private theorem am_transEnd (desc : AddressDescriptor) :
    AuxMemDom (ConcurrencyInterfaceV1.sail_translation_end desc : SailM Unit) :=
  am_logEvent _ rfl trivial

private theorem am_iteE {ε α : Type} (c : Prop) {inst : Decidable c} (p q : ExceptT ε SailM α)
    (hp : AuxMemDom (ExceptT.run p)) (hq : AuxMemDom (ExceptT.run q)) :
    AuxMemDom (ExceptT.run (@ite _ c inst p q)) := by
  by_cases hc : c <;> simp [hc, hp, hq]

private theorem am_diteE {ε α : Type} (c : Prop) {inst : Decidable c}
    (p : c → ExceptT ε SailM α) (q : ¬ c → ExceptT ε SailM α)
    (hp : ∀ h, AuxMemDom (ExceptT.run (p h))) (hq : ∀ h, AuxMemDom (ExceptT.run (q h))) :
    AuxMemDom (ExceptT.run (@dite _ c inst p q)) := by
  by_cases hc : c <;> simp [hc, hp, hq]

private theorem am_runSME {α : Type} (x : ArmFull.SailME α α) (hx : AuxMemDom (ExceptT.run x)) :
    AuxMemDom (ArmFull.SailME.run x) := by
  unfold ArmFull.SailME.run Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  refine am_bind _ _ hx fun r => ?_
  cases r with
  | ok a => exact am_pure a
  | error e =>
    cases e with
    | inl err => exact am_throw err
    | inr val => exact am_pure val

private theorem am_throwSME {ε α : Type} (e : ε) :
    AuxMemDom (ExceptT.run (ArmFull.SailME.throw e : ArmFull.SailME ε α)) :=
  am_pure (Except.error (Sum.inr e))

private theorem am_fuelOut {α : Type} : AuxMemDom (ArmFull.loopFuelExhausted () : SailM α) := by
  unfold ArmFull.loopFuelExhausted; exact am_throw _

private theorem am_untilG {α : Type} (fuel : Nat) (cond : α → SailM Bool) (init : α) (f : α → SailM α)
    (hc : ∀ a, AuxMemDom (cond a)) (hf : ∀ a, AuxMemDom (f a)) :
    AuxMemDom (ArmFull.sailUntilFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact am_fuelOut
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact am_bind _ _ (hf _) fun x => am_bind _ _ (hc x) fun _ => am_ite _ _ _ (am_pure _) (ih _)

private theorem am_whileG {α : Type} (fuel : Nat) (cond : α → SailM Bool) (init : α) (f : α → SailM α)
    (hc : ∀ a, AuxMemDom (cond a)) (hf : ∀ a, AuxMemDom (f a)) :
    AuxMemDom (ArmFull.sailWhileFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact am_fuelOut
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact am_bind _ _ (hc _) fun _ => am_ite _ _ _ (am_bind _ _ (hf _) fun x => ih x) (am_pure _)

private theorem am_untilE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε SailM Bool) (init : α)
    (f : α → ExceptT ε SailM α) (hc : ∀ a, AuxMemDom (ExceptT.run (cond a)))
    (hf : ∀ a, AuxMemDom (ExceptT.run (f a))) :
    AuxMemDom (ExceptT.run (ArmFull.sailUntilFuelM fuel cond init f)) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact am_fuelOut
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact am_bindE _ _ (hf _) fun x => am_bindE _ _ (hc x) fun _ => am_iteE _ _ _ (am_pureE _) (ih _)

private theorem am_whileE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε SailM Bool) (init : α)
    (f : α → ExceptT ε SailM α) (hc : ∀ a, AuxMemDom (ExceptT.run (cond a)))
    (hf : ∀ a, AuxMemDom (ExceptT.run (f a))) :
    AuxMemDom (ExceptT.run (ArmFull.sailWhileFuelM fuel cond init f)) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact am_fuelOut
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact am_bindE _ _ (hc _) fun _ => am_iteE _ _ _ (am_bindE _ _ (hf _) fun x => ih x) (am_pureE _)

private theorem am_forInListG {σ β : Type} (l : List σ) (b : β) (f : σ → β → SailM (ForInStep β))
    (hf : ∀ a b, AuxMemDom (f a b)) : AuxMemDom (forIn l b f) := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact am_pure _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine am_bind _ _ (hf a b) fun r => ?_
    cases r with
    | done b' => exact am_pure _
    | yield b' => exact ih b'

private theorem am_forInListE {ε σ β : Type} (l : List σ) (b : β)
    (f : σ → β → ExceptT ε SailM (ForInStep β)) (hf : ∀ a b, AuxMemDom (ExceptT.run (f a b))) :
    AuxMemDom (ExceptT.run (forIn l b f)) := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact am_pureE _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine am_bindE _ _ (hf a b) fun r => ?_
    cases r with
    | done b' => exact am_pureE _
    | yield b' => exact ih b'

private theorem am_intLoopG {β : Type} (range : IntRange)
    (f : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hf : ∀ i h b, AuxMemDom (f i h b)) (b : β) (i : Int) (hs : (i - range.start) % range.step = 0) :
    AuxMemDom (IntRange.forIn'.loop range f b i hs) := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left hmem]
    refine am_bind _ _ (hf _ _ _) fun r => ?_
    cases r with
    | done b' => exact am_pure _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right hmem]; exact am_pure _

private theorem am_forInIntG {β : Type} (r : IntRange) (b : β) (f : Int → β → SailM (ForInStep β))
    (hf : ∀ a b, AuxMemDom (f a b)) : AuxMemDom (forIn r b f) := by
  show AuxMemDom (IntRange.forIn' r b (fun a _ c => f a c))
  unfold IntRange.forIn'
  exact am_intLoopG _ _ (fun i _ c => hf i c) _ _ _

private theorem am_intLoopE {ε β : Type} (range : IntRange)
    (f : (i : Int) → i ∈ range → β → ExceptT ε SailM (ForInStep β))
    (hf : ∀ i h b, AuxMemDom (ExceptT.run (f i h b))) (b : β) (i : Int) (hs : (i - range.start) % range.step = 0) :
    AuxMemDom (ExceptT.run (IntRange.forIn'.loop range f b i hs)) := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left hmem]
    refine am_bindE _ _ (hf _ _ _) fun r => ?_
    cases r with
    | done b' => exact am_pureE _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right hmem]; exact am_pureE _

private theorem am_forInIntE {ε β : Type} (r : IntRange) (b : β)
    (f : Int → β → ExceptT ε SailM (ForInStep β)) (hf : ∀ a b, AuxMemDom (ExceptT.run (f a b))) :
    AuxMemDom (ExceptT.run (forIn r b f)) := by
  show AuxMemDom (ExceptT.run (IntRange.forIn' r b (fun a _ c => f a c)))
  unfold IntRange.forIn'
  exact am_intLoopE _ _ (fun i _ c => hf i c) _ _ _

universe u v
private theorem am_ndrec_symm_const {γ : Sort u} {α : Sort v} {a b : γ}
    (m : α) (h : b = a) : Eq.ndrec_symm (motive := fun _ => α) m h = m := by subst h; rfl

local macro "prove_aux_mem" : tactic =>
  `(tactic| repeat' first
    | assumption
    | ev_known IsaWitness.Std.Leak.SysWalkAuxAuto
    | (ev_head run Eq.ndrec_symm; simp only [am_ndrec_symm_const])
    | (ev_head Eq.ndrec_symm; simp only [am_ndrec_symm_const])
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; refine am_bind _ _ ?_ (fun _ => ?_))
    | (ev_head EStateM.tryCatch; refine am_tryCatch _ _ ?_ (fun _ => ?_))
    | (ev_head ArmFull.sailTryCatch; refine am_armTryCatch _ _ ?_ (fun _ => ?_))
    | (ev_head PreSail.sailTryCatch; refine am_sailTryCatch _ _ ?_ (fun _ => ?_))
    | (ev_head ite; refine am_ite _ _ _ ?_ ?_)
    | (ev_head dite; refine am_dite _ _ _ (fun _ => ?_) (fun _ => ?_))
    | (ev_head Functor.map; refine am_map _ _ ?_)
    | (ev_head Pure.pure; exact am_pure _)
    | (ev_head PreSail.readReg; exact am_readReg _)
    | (ev_head ArmFull.readReg; exact am_readReg _)
    | (ev_head ArmFull.writeReg; exact am_writeReg _ _)
    | (ev_head PreSail.writeReg; exact am_writeReg _ _)
    | (ev_head EStateM.throw; exact am_throw _)
    | (ev_head PreSail.logEvent; exact am_logEvent _ rfl trivial)
    | (ev_head PreSail.occLabel; exact am_occ _)
    | (ev_head PreSail.chooseAt; exact am_chooseAt _ _)
    | (ev_head PreSail.choose; exact am_choose _)
    | (ev_head ConcurrencyInterfaceV1.sail_translation_start; exact am_transStart _)
    | (ev_head ConcurrencyInterfaceV1.sail_translation_end; exact am_transEnd _)
    | (ev_head PreSail.sail_mem_write; exact am_memWrite_writeRequest _ _ _ _ _ _)
    | (ev_head ArmFull.SailME.run; refine am_runSME _ ?_)
    | (ev_head run Bind.bind; refine am_bindE _ _ ?_ (fun _ => ?_))
    | (ev_head run ite; refine am_iteE _ _ _ ?_ ?_)
    | (ev_head run dite; refine am_diteE _ _ _ (fun _ => ?_) (fun _ => ?_))
    | (ev_head run Pure.pure; exact am_pureE _)
    | (ev_head run MonadExcept.throw; exact am_throwE _)
    | (ev_head run MonadExceptOf.throw; exact am_throwE _)
    | (ev_head run ArmFull.SailME.throw; exact am_throwSME _)
    | (ev_head run ExceptT.lift; refine am_liftE _ ?_)
    | (ev_head run MonadLiftT.monadLift; refine am_monadLiftTE _ ?_)
    | (ev_head MonadLiftT.monadLift; refine am_monadLiftId _ ?_)
    | (ev_head run MonadLift.monadLift; refine am_monadLiftE _ ?_)
    | (ev_head run liftM; refine am_monadLiftTE _ ?_)
    | (ev_head run Functor.map; refine am_mapE _ _ ?_)
    | (ev_head ArmFull.sailUntilFuelM; refine am_untilG _ _ _ _ (fun _ => ?_) (fun _ => ?_))
    | (ev_head ArmFull.sailWhileFuelM; refine am_whileG _ _ _ _ (fun _ => ?_) (fun _ => ?_))
    | (ev_head run ArmFull.sailUntilFuelM; refine am_untilE _ _ _ _ (fun _ => ?_) (fun _ => ?_))
    | (ev_head run ArmFull.sailWhileFuelM; refine am_whileE _ _ _ _ (fun _ => ?_) (fun _ => ?_))
    | (ev_head ForIn.forIn; first | refine am_forInIntG _ _ _ (fun _ _ => ?_) | refine am_forInListG _ _ _ (fun _ _ => ?_))
    | (ev_head run ForIn.forIn; first | refine am_forInIntE _ _ _ (fun _ _ => ?_) | refine am_forInListE _ _ _ (fun _ _ => ?_))
    | ev_casesOn
    | ev_cases
    | ev_asrun
    | ev_unfold_head
    | (exact am_readReg _)
    | (exact am_writeReg _ _)
    | (exact am_occ _)
    | (exact am_chooseAt _ _)
    | (exact am_choose _)
    | (exact am_pure _)
    | (exact am_throw _)
    | (exact am_memWrite_writeRequest _ _ _ _ _ _)
    | (exact am_assert _ _)
    | (exact am_pick _ _)
    | (exact am_range _ _ _)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

#prop_gen ArmFull.Functions.CreateAccDescGPR AuxMemDom IsaWitness.Std.Leak.SysWalkAuxAuto by
  prove_aux_mem

#prop_gen ArmFull.Functions.__GIC_AcknowledgeInterrupt AuxMemDom IsaWitness.Std.Leak.SysWalkAuxAuto by
  prove_aux_mem

theorem SysWalkAuxAuto.ArmFull.Functions.gic_read_ram (offset : BitVec 16) :
    AuxMemDom (gic_read_ram offset) := by
  unfold _root_.ArmFull.Functions.gic_read_ram
  refine am_bind _ _ (SysWalkAuxAuto.ArmFull.Functions.CreateAccDescGPR _ _ _ _) fun acc => ?_
  refine am_bind _ _ (am_memRead_of _ ?_) fun res => ?_
  · intro hpa i hi
    have hdiv : (read_request acc none 4
        (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (GIC_BASE +++ offset) 56) 64)
        (Sail.BitVec.zeroExtend (GIC_BASE +++ offset) 56)).pa.toNat / 2 ^ 16 = GIC_BASE.toNat := by
      rw [← Nat.shiftRight_eq_div_pow]; exact hpa
    have hsh1 : (GIC_BASE.toNat <<< 16) = GIC_BASE.toNat * 65536 := by decide
    have hsh2 : ((GIC_BASE.toNat + 1) <<< 16) = (GIC_BASE.toNat + 1) * 65536 := by decide
    rw [hsh1, hsh2]
    omega
  · cases res with
    | Ok _ => exact am_pure _
    | Err _ => exact am_bind _ _ (am_assert false _) fun _ => am_throw _

theorem SysWalkAuxAuto.ArmFull.Functions.__ReadGIC (offset : BitVec 16) :
    AuxMemDom (__ReadGIC offset) := by
  unfold _root_.ArmFull.Functions.__ReadGIC
  split
  · exact am_pure _
  · exact am_pure _
  · exact am_bind _ _ (SysWalkAuxAuto.ArmFull.Functions.gic_read_ram 0x1C04#16) fun _ => (SysWalkAuxAuto.ArmFull.Functions.gic_read_ram 0x1C04#16)
  · exact am_bind _ _ (am_readReg _) fun _ => am_readReg _
  · exact am_bind _ _ (SysWalkAuxAuto.ArmFull.Functions.__GIC_AcknowledgeInterrupt ()) fun _ => am_pure _
  · exact am_pure _
  · exact am_pure _

theorem SysWalkAuxAuto.ArmFull.Functions.PhysMemRead (desc : AddressDescriptor) (size : Nat)
    (accdesc : AccessDescriptor) (ti : Option TranslationInfo) :
    AuxMemDom (PhysMemRead desc size accdesc ti) := by
  unfold _root_.ArmFull.Functions.PhysMemRead
  by_cases hcond : ((size ≥b 4) && ((Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address
      (Sail.Int.toNatChecked (((Sail.BitVec.length desc.paddress.address) -i 1))) 16)) ==
      (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) GIC_BASE)))) = true
  · rw [ite_eq_left hcond]
    exact am_bind _ _ (SysWalkAuxAuto.ArmFull.Functions.__ReadGIC _) fun _ => am_pure _
  · rw [ite_eq_right hcond]
    refine am_ite _ _ _ (am_pure _) ?_
    refine am_bind _ _ (am_memRead_of _ ?_) fun _ => am_pure _
    intro hpa i hi
    simp only [read_request] at hpa ⊢
    have hltSize : size < 4 := by
      apply Classical.byContradiction; intro hge
      have hge' : size ≥ 4 := Nat.le_of_not_lt hge
      apply hcond
      have hgeB : (size ≥b 4) = true := decide_eq_true hge'
      have hpaEq : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address
          (Sail.Int.toNatChecked (((Sail.BitVec.length desc.paddress.address) -i 1))) 16)) =
          (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) GIC_BASE)) := by
        apply BitVec.eq_of_toNat_eq
        have h1 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address
            (Sail.Int.toNatChecked (((Sail.BitVec.length desc.paddress.address) -i 1))) 16)).toNat =
            desc.paddress.address.toNat >>> 16 := by
          have hlt : desc.paddress.address.toNat >>> 16 < 2 ^ 40 := by
            rw [Nat.shiftRight_eq_div_pow]; have := desc.paddress.address.isLt; omega
          have h55 : Sail.Int.toNatChecked ((Sail.BitVec.length desc.paddress.address) -i 1) = 55 := rfl
          rw [h55]
          simp only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb]
          rw [BitVec.extractLsb_toNat]
          exact Nat.mod_eq_of_lt hlt
        have h2 : (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) GIC_BASE)).toNat =
            GIC_BASE.toNat := by decide
        rw [h1, h2]
        exact hpa
      rw [hpaEq]; simp [hgeB]
    have hdiv : desc.paddress.address.toNat / 2 ^ 16 = GIC_BASE.toNat := by
      rw [← Nat.shiftRight_eq_div_pow]; exact hpa
    have hsh1 : (GIC_BASE.toNat <<< 16) = GIC_BASE.toNat * 65536 := by decide
    have hsh2 : ((GIC_BASE.toNat + 1) <<< 16) = (GIC_BASE.toNat + 1) * 65536 := by decide
    change (GIC_BASE.toNat <<< 16) ≤ desc.paddress.address.toNat + i ∧
      desc.paddress.address.toNat + i < ((GIC_BASE.toNat + 1) <<< 16) + 3
    rw [hsh1, hsh2]
    omega

#prop_gen ArmFull.Functions.AArch64_TranslateAddress AuxMemDom IsaWitness.Std.Leak.SysWalkAuxAuto by
  prove_aux_mem

private theorem writeBytes_eraseValue (e : Event) :
    writeBytes (eraseValue e) = writeBytes e := by
  cases e <;> rfl

private theorem flatMap_writeBytes_eq_of_erase {l1 l2 : List Event}
    (h : l1.map eraseValue = l2.map eraseValue) :
    l1.flatMap writeBytes = l2.flatMap writeBytes := by
  have h1 : (l1.map eraseValue).flatMap writeBytes = l1.flatMap writeBytes := by
    clear h; induction l1 with
    | nil => rfl
    | cons e es ih => simp [List.flatMap_cons, writeBytes_eraseValue, ih]
  have h2 : (l2.map eraseValue).flatMap writeBytes = l2.flatMap writeBytes := by
    clear h; induction l2 with
    | nil => rfl
    | cons e es ih => simp [List.flatMap_cons, writeBytes_eraseValue, ih]
  rw [← h1, h, h2]

private theorem get_eq_of_memOf_and_isSome {s1 s2 : State} {pa : Nat}
    (hm : memOf s1 pa = memOf s2 pa)
    (h1 : (s1.mem.get? pa).isSome = true)
    (h2 : (s2.mem.get? pa).isSome = true) :
    s1.mem.get? pa = s2.mem.get? pa := by
  unfold memOf at hm
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
    ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?] at hm
  cases hg1 : s1.mem.get? pa with
  | none => rw [hg1] at h1; cases h1
  | some b1 =>
    cases hg2 : s2.mem.get? pa with
    | none => rw [hg2] at h2; cases h2
    | some b2 =>
      rw [hg1, hg2] at hm
      simp only [Option.getD_some] at hm
      exact congrArg some hm

/-- Paired `AArch64_TranslateAddress` under the EL0 release walk controls + `PublicGicMmio`,
discharging `PreservesAuxFields` and memory-domain synchronization automatically via `AuxMemDom`. -/
theorem translateAddress_lowEq_sys
    (D : Nat → Prop) (s1 s2 m1 m2 : State)
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    (ad1 ad2 : AddressDescriptor)
    (htlb : Register.__tlb_enabled.get s1.regs = false)
    (hrme : featureAt s1.regs .FEAT_RME = false)
    (hreg : IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s1 = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s1.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s1.regs) = 0#1)
    (hgic : PublicGicMmio s1 s2)
    (hel0 : acc.el = EL0)
    (hlow : LowEq D s1 s2)
    (h1 : AArch64_TranslateAddress va acc aligned size s1 = .ok ad1 m1)
    (h2 : AArch64_TranslateAddress va acc aligned size s2 = .ok ad2 m2)
    (hpub : ∀ pa ∈ nonDataReadBytes (eventDelta s1 m1), ¬ D pa) :
    ad1 = ad2 ∧
      (eventDelta s1 m1).map eraseValue = (eventDelta s2 m2).map eraseValue ∧
      LowEq D m1 m2 := by
  let Rel : State → Prop := fun s =>
    IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1
  have hwalk := walkLeak_of_releaseControls Rel (fun _ h => h)
  have haux := SysWalkAuxAuto.ArmFull.Functions.AArch64_TranslateAddress va acc aligned size
  unfold AuxMemDom at haux
  have haux1 := haux s1
  have haux2 := haux s2
  rw [h1] at haux1; dsimp only [resultState] at haux1
  rw [h2] at haux2; dsimp only [resultState] at haux2
  obtain ⟨hc1, ho1, _, _, hchg1, hwb1, hgicEv1⟩ := haux1
  obtain ⟨hc2, ho2, _, _, hchg2, hwb2, _⟩ := haux2
  have hne := translateAddress_nonGicNonExplicit va acc aligned size hel0 s1 m1 ad1
    htlb hrme hreg hmde hhde h1
  have hcs : s1.choiceState = s2.choiceState := by
    simpa using congrArg (fun s : State => s.choiceState) hlow.rest
  have hco : s1.choiceOcc = s2.choiceOcc := by
    simpa using congrArg (fun s : State => s.choiceOcc) hlow.rest
  have hreads : ∀ pa ∈ (eventDelta s1 m1).flatMap readBytes, memOf s1 pa = memOf s2 pa := by
    intro pa hpa
    rw [List.mem_flatMap] at hpa
    obtain ⟨e, heMem, hpaE⟩ := hpa
    apply memOf_eq_of_get_eq
    rcases hne.2 e heMem with hGic | ⟨hNonEx, _, _⟩
    · cases e with
      | memRead pa0 n va' k v =>
        have hgi := hgicEv1 _ heMem hGic
        simp only [readBytes, List.mem_range'] at hpaE
        obtain ⟨i, hi, rfl⟩ := hpaE
        have ⟨hlo, hhi⟩ := hgi i hi
        simpa [Nat.one_mul] using hgic (pa0 + i) hlo hhi
      | _ => cases hGic
    · apply hlow.mem pa
      apply hpub pa
      rw [nonDataReadBytes, List.mem_flatMap]
      refine ⟨e, heMem, ?_⟩
      cases e with
      | memRead pa0 n va' k v =>
        change isExplicitV2 k = false at hNonEx
        have hne1 : isExplicit k = false := by
          cases k with
          | AK_explicit _ => simp [isExplicitV2] at hNonEx
          | _ => rfl
        simpa [hne1] using hpaE
      | _ => simp [readBytes] at hpaE
  obtain ⟨had, hev, hregs, hcs', hco', hmemOf⟩ :=
    hwalk s1 s2 va acc aligned size ad1 ad2 m1 m2
      ⟨hreg, hmde, hhde⟩ htlb hrme hel0 hlow.regs hcs hco h1 h2 hreads
  refine ⟨had, hev, ?_⟩
  have hwbEq : (eventDelta s1 m1).flatMap writeBytes = (eventDelta s2 m2).flatMap writeBytes :=
    flatMap_writeBytes_eq_of_erase hev
  refine ⟨hregs, ?_, ?_⟩
  · intro pa hnotD
    have hsm : s1.mem.get? pa = s2.mem.get? pa := hlow.mem pa hnotD
    by_cases hw : pa ∈ (eventDelta s1 m1).flatMap writeBytes
    · have hw2 : pa ∈ (eventDelta s2 m2).flatMap writeBytes := hwbEq ▸ hw
      exact get_eq_of_memOf_and_isSome (hmemOf pa (memOf_eq_of_get_eq hsm)) (hwb1 pa hw) (hwb2 pa hw2)
    · have hw2 : pa ∉ (eventDelta s2 m2).flatMap writeBytes := hwbEq ▸ hw
      have hm1 : m1.mem.get? pa = s1.mem.get? pa := (hchg1 pa).resolve_right hw
      have hm2 : m2.mem.get? pa = s2.mem.get? pa := (hchg2 pa).resolve_right hw2
      rw [hm1, hm2, hsm]
  · have hcyc : m1.cycleCount = m2.cycleCount := by
      rw [hc1, hc2]; simpa using congrArg (fun s : State => s.cycleCount) hlow.rest
    have hout : m1.sailOutput = m2.sailOutput := by
      rw [ho1, ho2]; simpa using congrArg (fun s : State => s.sailOutput) hlow.rest
    cases m1; cases m2
    simp only at hcs' hco' hcyc hout ⊢
    cases hcs'; cases hco'; cases hcyc; cases hout; rfl


end IsaWitness.Std.Leak
end
