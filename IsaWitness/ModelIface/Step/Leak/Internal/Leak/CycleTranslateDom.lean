/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkNoExplicit
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkNoExplicit
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemCalls
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleTranslateAux
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Pair

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Kit.Closure

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

@[expose] public section

/-- A state transition is memory-domain tracked if it is event-append-only and the set of newly
populated memory addresses is exactly the `writeBytes` of its emitted events. -/
def MemWriteTracked (s t : State) : Prop :=
  EventsPrefix s t ∧
  ∀ pa, t.mem.get? pa = none ↔ s.mem.get? pa = none ∧ pa ∉ (eventDelta s t).flatMap writeBytes

/-- An action whose every `.ok` transition satisfies `MemWriteTracked`. -/
def MemWriteTrackedAction {α : Type} (m : SailM α) : Prop :=
  (∀ s v t, m s = .ok v t → MemWriteTracked s t) ∧ True

theorem MemWriteTrackedAction.ok {α : Type} {m : SailM α} (h : MemWriteTrackedAction m) :
    ∀ s v t, m s = .ok v t → MemWriteTracked s t := h.1

private abbrev MemWriteTrackedActionE {ε α : Type} (m : SailME ε α) : Prop :=
  MemWriteTrackedAction (ExceptT.run m)

theorem writeBytes_eraseValue (e : Event) : writeBytes (eraseValue e) = writeBytes e := by
  cases e <;> rfl

theorem flatMap_writeBytes_eraseValue (es : List Event) :
    (es.map eraseValue).flatMap writeBytes = es.flatMap writeBytes := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.flatMap_cons, writeBytes_eraseValue, ih]

theorem MemWriteTracked.refl (s : State) : MemWriteTracked s s := by
  refine ⟨EventsPrefix.refl s, fun pa => ?_⟩
  simp [eventDelta]

theorem MemWriteTracked.trans {s m t : State}
    (h1 : MemWriteTracked s m) (h2 : MemWriteTracked m t) : MemWriteTracked s t := by
  refine ⟨h1.1.trans h2.1, fun pa => ?_⟩
  rw [h2.2 pa, h1.2 pa, h1.1.eventDelta_append h2.1, List.flatMap_append, List.mem_append]
  exact ⟨fun ⟨⟨hs, h1n⟩, h2n⟩ => ⟨hs, fun h => h.elim h1n h2n⟩,
         fun ⟨hs, hn⟩ => ⟨⟨hs, fun h => hn (.inl h)⟩, fun h => hn (.inr h)⟩⟩

theorem MemWriteTracked.of_mem_events_eq {s t : State}
    (hm : t.mem = s.mem) (he : t.events = s.events) : MemWriteTracked s t := by
  refine ⟨EventsPrefix.of_eq he, fun pa => ?_⟩
  have hd : eventDelta s t = [] := by
    simp [eventDelta, he]
  simp [hm, hd]

theorem MemWriteTracked.of_push_nonWrite {s t : State} {e : Event}
    (hm : t.mem = s.mem) (he : t.events = s.events.push e) (hw : writeBytes e = []) :
    MemWriteTracked s t := by
  have happ : t.events.toList = s.events.toList ++ [e] := by simp [he]
  refine ⟨EventsPrefix.of_append happ, fun pa => ?_⟩
  rw [eventDelta_of_append happ, hm]
  simp [hw]

theorem mwt_pure {α : Type} (a : α) : MemWriteTrackedAction (Pure.pure a : SailM α) :=
  ⟨fun s v t h => by cases h; exact MemWriteTracked.refl s, trivial⟩

theorem mwt_throw {α : Type} (e : Sail.Error exception) : MemWriteTrackedAction (throw e : SailM α)
    :=
  ⟨(fun s v t h => by cases h), trivial⟩

theorem mwt_bind {α β : Type} {x : SailM α} {k : α → SailM β}
    (hx : MemWriteTrackedAction x) (hk : ∀ a, MemWriteTrackedAction (k a)) :
    MemWriteTrackedAction (x >>= k) := ⟨fun s b t h => by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u =>
    simp [EStateM.bind, ox] at h
    exact (hx.ok s a u ox).trans ((hk a).ok u b t h), trivial⟩

theorem mwt_map {α β : Type} (f : α → β) {x : SailM α} (hx : MemWriteTrackedAction x) :
    MemWriteTrackedAction (f <$> x) := ⟨fun s b t h => by
  change EStateM.map f x s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.map, ox] at h
  | ok a u =>
    simp [EStateM.map, ox] at h
    rcases h with ⟨_, rfl⟩
    exact hx.ok s a u ox, trivial⟩

theorem mwt_ite {α : Type} (c : Prop) [Decidable c] {x y : SailM α}
    (hx : c → MemWriteTrackedAction x) (hy : ¬ c → MemWriteTrackedAction y) :
    MemWriteTrackedAction (if c then x else y) := by
  split
  · next hc => exact hx hc
  · next hc => exact hy hc

private theorem mwtE_pure {ε α : Type} (a : α) : MemWriteTrackedActionE (ε := ε) (Pure.pure a) :=
  mwt_pure (Except.ok a)

private theorem mwtE_early {ε α : Type} (e : ε) :
    MemWriteTrackedActionE (ArmFull.SailME.throw e : SailME ε α) :=
  mwt_pure (Except.error (Sum.inr e))

private theorem mwtE_lift {ε α : Type} {m : SailM α} (hm : MemWriteTrackedAction m) :
    MemWriteTrackedActionE (ε := ε) (liftM m) :=
  mwt_map Except.ok hm

private theorem mwtE_run {α : Type} {m : SailME α α} (hm : MemWriteTrackedActionE m) :
    MemWriteTrackedAction (ArmFull.SailME.run m) := by
  unfold ArmFull.SailME.run PreSail.PreSailME.run
  refine mwt_bind hm fun result => ?_
  cases result with
  | ok a => exact mwt_pure a
  | error e =>
    cases e with
    | inl e => exact mwt_throw e
    | inr a => exact mwt_pure a

private theorem mwtE_exceptCont {ε α β : Type} (f : α → SailME ε β)
    (r : Except (Sail.Error exception ⊕ ε) α)
    (hf : ∀ a, MemWriteTrackedActionE (f a)) :
    MemWriteTrackedAction (ExceptT.bindCont f r) := by
  cases r with
  | error e => exact mwt_pure (Except.error e)
  | ok a => exact hf a

private theorem mwtE_bind {ε α β : Type} {x : SailME ε α} {k : α → SailME ε β}
    (hx : MemWriteTrackedActionE x) (hk : ∀ a, MemWriteTrackedActionE (k a)) :
    MemWriteTrackedActionE (x >>= k) := by
  have eq : ExceptT.run (x >>= k) =
      (ExceptT.run x >>= fun result : Except (Sail.Error exception ⊕ ε) α =>
        match result with
        | .ok a => ExceptT.run (k a)
        | .error e => pure (.error e)) := by
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk]
    congr 1; funext result; cases result <;> rfl
  unfold MemWriteTrackedActionE
  rw [eq]
  refine mwt_bind hx fun result => ?_
  cases result with
  | ok a => exact hk a
  | error e => exact mwt_pure (Except.error e)

private theorem mwtE_map {ε α β : Type} (f : α → β) {x : SailME ε α}
    (hx : MemWriteTrackedActionE x) : MemWriteTrackedActionE (f <$> x) := by
  change MemWriteTrackedAction (ExceptT.run (f <$> x : SailME ε β))
  have eq : ExceptT.run (f <$> x : SailME ε β) =
      (ExceptT.run x >>= fun result : Except (Sail.Error exception ⊕ ε) α =>
        pure (result.map f)) := by
    simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk]
    congr 1; funext result; cases result <;> rfl
  rw [eq]
  exact mwt_bind hx (fun a => mwt_pure (a.map f))

private theorem mwtE_ite {ε α : Type} (c : Prop) [Decidable c] {x y : SailME ε α}
    (hx : c → MemWriteTrackedActionE x) (hy : ¬ c → MemWriteTrackedActionE y) :
    MemWriteTrackedActionE (if c then x else y) := by
  split
  · next hc => exact hx hc
  · next hc => exact hy hc

private theorem mwtE_until {ε α : Type} (fuel : Nat) (cond : α → SailME ε Bool)
    (body : α → SailME ε α)
    (hc : ∀ a, MemWriteTrackedActionE (cond a))
    (hb : ∀ a, MemWriteTrackedActionE (body a))
    (init : α) :
    MemWriteTrackedActionE (sailUntilFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero =>
    simp only [sailUntilFuelM]
    exact mwtE_lift (mwt_throw _)
  | succ n ih =>
    simp only [sailUntilFuelM]
    refine mwtE_bind (hb init) fun next => mwtE_bind (hc next) fun done => ?_
    cases done
    · exact ih next
    · exact mwtE_pure next

private theorem mwt_until {α : Type} (fuel : Nat) (cond : α → SailM Bool)
    (body : α → SailM α)
    (hc : ∀ a, MemWriteTrackedAction (cond a))
    (hb : ∀ a, MemWriteTrackedAction (body a))
    (init : α) :
    MemWriteTrackedAction (sailUntilFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero =>
    simp only [sailUntilFuelM]
    exact mwt_throw _
  | succ n ih =>
    simp only [sailUntilFuelM]
    refine mwt_bind (hb init) fun next => mwt_bind (hc next) fun done => ?_
    cases done
    · exact ih next
    · exact mwt_pure next



private theorem mwtE_while {ε α : Type} (fuel : Nat) (cond : α → SailME ε Bool)
    (body : α → SailME ε α)
    (hc : ∀ a, MemWriteTrackedActionE (cond a))
    (hb : ∀ a, MemWriteTrackedActionE (body a))
    (init : α) :
    MemWriteTrackedActionE (sailWhileFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero =>
    simp only [sailWhileFuelM]
    exact mwtE_lift (mwt_throw _)
  | succ n ih =>
    simp only [sailWhileFuelM]
    refine mwtE_bind (hc init) fun cont => ?_
    cases cont
    · exact mwtE_pure init
    · exact mwtE_bind (hb init) fun next => ih next

private theorem mwt_while {α : Type} (fuel : Nat) (cond : α → SailM Bool)
    (body : α → SailM α)
    (hc : ∀ a, MemWriteTrackedAction (cond a))
    (hb : ∀ a, MemWriteTrackedAction (body a))
    (init : α) :
    MemWriteTrackedAction (sailWhileFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero =>
    simp only [sailWhileFuelM]
    exact mwt_throw _
  | succ n ih =>
    simp only [sailWhileFuelM]
    refine mwt_bind (hc init) fun cont => ?_
    cases cont
    · exact mwt_pure init
    · exact mwt_bind (hb init) fun next => ih next

private theorem mwtIntLoop {β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hb : ∀ i h v, MemWriteTrackedAction (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    MemWriteTrackedAction (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
    exact mwt_bind (hb idx mem v) fun
      | .done a => mwt_pure a
      | .yield a => ih a
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
    exact mwt_pure v


private theorem mwtIntLoopE {ε β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailME ε (ForInStep β))
    (hb : ∀ i h v, MemWriteTrackedActionE (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    MemWriteTrackedActionE (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
    exact mwtE_bind (hb idx mem v) fun
      | .done a => mwtE_pure a
      | .yield a => ih a
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
    exact mwtE_pure v

private theorem mwt_forIn {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (hb : ∀ i v, MemWriteTrackedAction (body i v)) :
    MemWriteTrackedAction (forIn range init body) :=
  mwtIntLoop range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)

private theorem mwtE_forIn {ε β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailME ε (ForInStep β)) (hb : ∀ i v, MemWriteTrackedActionE (body i v)) :
    MemWriteTrackedActionE (forIn range init body) :=
  mwtIntLoopE range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)

theorem mwt_readReg {α : Type} (r : RegisterRef Regs α) :
    MemWriteTrackedAction (ArmFull.readReg r : SailM α) := ⟨fun s v t h => by
  simp only [ArmFull.readReg, PreSail.readReg, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, Bind.bind] at h
  cases h
  exact MemWriteTracked.refl s, trivial⟩

theorem mwt_writeReg {α : Type} (r : RegisterRef Regs α) (val : α) :
    MemWriteTrackedAction (ArmFull.writeReg r val : SailM PUnit) := ⟨fun s v t h => by
  simp only [ArmFull.writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet] at h
  cases h
  exact MemWriteTracked.of_mem_events_eq rfl rfl, trivial⟩

theorem mwt_occLabel (site : Nat) :
    MemWriteTrackedAction (ArmFull.occLabel site : SailM ChoiceLabel) := ⟨fun s v t h => by
  simp only [ArmFull.occLabel, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet] at h
  cases h
  exact MemWriteTracked.of_mem_events_eq rfl rfl, trivial⟩

theorem mwt_assert (test : Bool) (msg : String) :
    MemWriteTrackedAction (ArmFull.assert test msg : SailM PUnit) := ⟨fun s v t h => by
  cases test with
  | false => cases h
  | true =>
    simp only [ArmFull.assert, PreSail.assert, pure] at h
    cases h
    exact MemWriteTracked.refl s, trivial⟩

theorem mwt_choose_bool (l : ChoiceLabel) :
    MemWriteTrackedAction (ArmFull.undefined_bool_at l () : SailM Bool) := ⟨fun s v t h => by
  simp only [ArmFull.undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind, Pure.pure,
        EStateM.pure] at h
  cases h
  exact MemWriteTracked.refl s, trivial⟩

theorem mwt_choose_bv (l : ChoiceLabel) (n : Nat) :
    MemWriteTrackedAction (ArmFull.undefined_bitvector_at l n : SailM (BitVec n)) :=
      ⟨fun s v t h => by
  simp only [ArmFull.undefined_bitvector_at, PreSail.undefined_bitvector_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind, Pure.pure,
        EStateM.pure] at h
  cases h
  exact MemWriteTracked.refl s, trivial⟩

theorem mwt_choose_int (l : ChoiceLabel) :
    MemWriteTrackedAction (ArmFull.undefined_int_at l () : SailM Int) := ⟨fun s v t h => by
  simp only [ArmFull.undefined_int_at, PreSail.undefined_int_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind, Pure.pure,
        EStateM.pure] at h
  cases h
  exact MemWriteTracked.refl s, trivial⟩

theorem mwt_choose_range (l : ChoiceLabel) (lo hi : Int) :
    MemWriteTrackedAction (ArmFull.undefined_range_at l lo hi : SailM Int) := ⟨(fun s v t h => by
  unfold ArmFull.undefined_range_at PreSail.undefined_range_at at h
  by_cases hle : lo ≤ hi
  · simp only [hle, PreSail.chooseAt, get, getThe, MonadStateOf.get, Bind.bind, Pure.pure] at h
    cases h
    exact MemWriteTracked.refl s
  · simp only [hle] at h
    cases h), trivial⟩

theorem mwt_internal_pick_at {α : Type} (l : ChoiceLabel) (xs : List α) :
    MemWriteTrackedAction (ArmFull.internal_pick_at l xs : SailM α) := ⟨fun s v t h => by
  unfold ArmFull.internal_pick_at PreSail.internal_pick_at at h
  cases xs with
  | nil => cases h
  | cons a tl =>
    simp only [PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at h
    cases h
    exact MemWriteTracked.refl s, trivial⟩


theorem mwt_sail_translation_start (tsi : TranslationStartInfo) :
    MemWriteTrackedAction (ConcurrencyInterfaceV1.sail_translation_start tsi : SailM PUnit) :=
      ⟨fun s v t h => by
  change (PreSail.sail_translation_start tsi : SailM _) s = .ok v t at h
  unfold PreSail.sail_translation_start PreSail.logEvent at h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h
  cases h
  exact MemWriteTracked.of_push_nonWrite rfl rfl rfl, trivial⟩

theorem mwt_sail_translation_end (ad : AddressDescriptor) :
    MemWriteTrackedAction (ConcurrencyInterfaceV1.sail_translation_end ad : SailM PUnit) :=
      ⟨fun s v t h => by
  change (PreSail.sail_translation_end ad : SailM _) s = .ok v t at h
  unfold PreSail.sail_translation_end PreSail.logEvent at h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h
  cases h
  exact MemWriteTracked.of_push_nonWrite rfl rfl rfl, trivial⟩

theorem mwt_sail_mem_read {n : Nat}
    (req : Mem_read_request n 64 (BitVec 56) (Option TranslationInfo) arm_acc_type) :
    MemWriteTrackedAction (ConcurrencyInterfaceV1.sail_mem_read req : SailM _) := ⟨fun s v t h => by
  have ht := sail_mem_read_state_eq req s t v h
  subst ht
  exact MemWriteTracked.of_push_nonWrite rfl rfl rfl, trivial⟩

private theorem foldl_insert_get?_none (l : List (Nat × BitVec 8))
    (m : Std.ExtHashMap Nat (BitVec 8)) (addr : Nat) :
    (l.foldl (fun m p => m.insert p.1 p.2) m).get? addr = none ↔
      m.get? addr = none ∧ addr ∉ l.map Prod.fst := by
  induction l generalizing m with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.mem_cons, not_or]
    rw [ih (m.insert p.1 p.2)]
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?]
    rw [Std.ExtHashMap.getElem?_insert]
    by_cases h : p.1 = addr
    · subst h
      simp
    · simp [beq_iff_eq, h, Ne.symm h]

private theorem ofFn_map_fst (base n : Nat) (f : Fin n → BitVec 8) :
    (List.ofFn fun i : Fin n => (base + i.val, f i)).map Prod.fst = List.range' base n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_range']

theorem mwt_sail_mem_write_some {n : Nat}
    (req : Mem_write_request n 64 (BitVec 56) (Option TranslationInfo) arm_acc_type)
    (val : BitVec (8 * n)) (hv : req.value = some val) :
    MemWriteTrackedAction (ConcurrencyInterfaceV1.sail_mem_write req : SailM _) :=
      ⟨fun s v t h => by
  change (PreSail.sail_mem_write req : SailM _) s = .ok v t at h
  rw [Mem.Store.sailMemWrite_run req val hv s] at h
  cases h
  have happ : ({ s with
      events := s.events.push
          (.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag),
      mem :=
        (List.ofFn fun i : Fin n => (req.pa.toNat + i.val, val.extractLsb' (8 * i.val) 8)).foldl
        (fun m p => m.insert p.1 p.2) s.mem } : State).events.toList =
      s.events.toList ++
          [.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag] :=
        by
    simp
  refine ⟨EventsPrefix.of_append happ, fun pa => ?_⟩
  rw [eventDelta_of_append happ]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, writeBytes]
  rw [foldl_insert_get?_none, ofFn_map_fst], trivial⟩

end

namespace MWTSeed.ArmFull.Functions

theorem start_translation (tsi : TranslationStartInfo) :
    MemWriteTrackedAction (_root_.ArmFull.Functions.start_translation tsi) := ⟨fun s v t h => by
  unfold _root_.ArmFull.Functions.start_translation at h
  change (PreSail.sail_translation_start tsi : SailM _) s = .ok v t at h
  unfold PreSail.sail_translation_start PreSail.logEvent at h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h
  cases h
  exact MemWriteTracked.of_push_nonWrite rfl rfl rfl, trivial⟩

theorem end_translation (ad : AddressDescriptor) :
    MemWriteTrackedAction (_root_.ArmFull.Functions.end_translation ad) := ⟨fun s v t h => by
  unfold _root_.ArmFull.Functions.end_translation at h
  change (PreSail.sail_translation_end ad : SailM _) s = .ok v t at h
  unfold PreSail.sail_translation_end PreSail.logEvent at h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h
  cases h
  exact MemWriteTracked.of_push_nonWrite rfl rfl rfl, trivial⟩

end MWTSeed.ArmFull.Functions

macro "mwt_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_known MWTLeaf
  | ev_known IsaWitness.Std.Leak.MWTSeed
  | (ev_head ExceptT.bindCont; refine mwtE_exceptCont _ _ ?_)
  | (ev_head run Bind.bind; refine mwtE_bind ?_ (fun _ => ?_))
  | (ev_head Bind.bind; first
      | refine mwtE_bind ?_ (fun _ => ?_)
      | refine mwt_bind ?_ (fun _ => ?_))
  | (ev_head ArmFull.SailME.run; refine mwtE_run ?_)
  | (ev_head run ArmFull.SailME.throw; exact mwtE_early _)
  | (ev_head ArmFull.SailME.throw; exact mwtE_early _)
  | (ev_head run liftM; refine mwtE_lift ?_)
  | (ev_head liftM; refine mwtE_lift ?_)
  | (ev_head run Functor.map; refine mwtE_map _ ?_)
  | (ev_head Functor.map; first | refine mwtE_map _ ?_ | refine mwt_map _ ?_)
  | (ev_head run sailUntilFuelM; refine mwtE_until _ _ _ (fun _ => ?_) (fun _ => ?_) _)
  | (ev_head sailUntilFuelM; first
      | refine mwtE_until _ _ _ (fun _ => ?_) (fun _ => ?_) _
      | refine mwt_until _ _ _ (fun _ => ?_) (fun _ => ?_) _)
  | (ev_head run sailWhileFuelM; refine mwtE_while _ _ _ (fun _ => ?_) (fun _ => ?_) _)
  | (ev_head sailWhileFuelM; first
      | refine mwtE_while _ _ _ (fun _ => ?_) (fun _ => ?_) _
      | refine mwt_while _ _ _ (fun _ => ?_) (fun _ => ?_) _)
  | (ev_head run ForIn.forIn; refine mwtE_forIn _ _ _ (fun _ _ => ?_))
  | (ev_head ForIn.forIn; first
      | refine mwtE_forIn _ _ _ (fun _ _ => ?_)
      | refine mwt_forIn _ _ _ (fun _ _ => ?_))
  | (ev_head run ite; refine mwtE_ite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head ite; first
      | refine mwtE_ite _ (fun _ => ?_) (fun _ => ?_)
      | refine mwt_ite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; split)
  | (ev_head run dite; split)
  | exact mwtE_pure _
  | exact mwt_pure _
  | exact mwt_throw _
  | (ev_head ArmFull.readReg; exact mwt_readReg _)
  | (ev_head ArmFull.writeReg; exact mwt_writeReg _ _)
  | (ev_head ArmFull.occLabel; exact mwt_occLabel _)
  | (ev_head ArmFull.assert; exact mwt_assert _ _)
  | (ev_head ArmFull.undefined_bool_at; exact mwt_choose_bool _)
  | (ev_head ArmFull.undefined_bitvector_at; exact mwt_choose_bv _ _)
  | (ev_head ArmFull.undefined_int_at; exact mwt_choose_int _)
  | (ev_head ArmFull.undefined_range_at; exact mwt_choose_range _ _ _)
  | (ev_head ArmFull.internal_pick_at; exact mwt_internal_pick_at _ _)
  | (ev_head ConcurrencyInterfaceV1.sail_translation_start; exact mwt_sail_translation_start _)
  | (ev_head ConcurrencyInterfaceV1.sail_translation_end; exact mwt_sail_translation_end _)
  | (ev_head ConcurrencyInterfaceV1.sail_mem_read; exact mwt_sail_mem_read _)
  | (ev_head ConcurrencyInterfaceV1.sail_mem_write; exact mwt_sail_mem_write_some _ _ rfl)
  | (split <;> try subst_vars)
  | ev_casesOn
  | ev_cases
  | ev_asrun
  | ev_unfold_head)

@[expose] public section

#scoped_call_slice ArmFull.Functions.AArch64_S1Walk
  using MemWriteTrackedAction as MWTLeaf reusing [IsaWitness.Std.Leak.MWTSeed]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 400 callees_only by mwt_step

theorem _root_.MWTLeaf.ArmFull.Functions.AArch64_S1Walk
    (fault_in : FaultRecord) (walkparams : S1TTWParams) (va : BitVec 64)
    (regime : Regime) (accdesc : AccessDescriptor) (N : Nat) :
    MemWriteTrackedAction (ArmFull.Functions.AArch64_S1Walk fault_in walkparams va regime accdesc N)
        :=
      by
  unfold ArmFull.Functions.AArch64_S1Walk
  mwt_step

#scoped_call_slice ArmFull.Functions.AArch64_S1Translate
  using MemWriteTrackedAction as MWTLeaf reusing [IsaWitness.Std.Leak.MWTSeed]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 400 callees_only by mwt_step

theorem _root_.MWTLeaf.ArmFull.Functions.AArch64_S1Translate
    (fault_in : FaultRecord) (regime : Regime) (va : BitVec 64)
    (aligned : Bool) (accdesc : AccessDescriptor) :
    MemWriteTrackedAction (ArmFull.Functions.AArch64_S1Translate fault_in regime va aligned accdesc)
        :=
      by
  unfold ArmFull.Functions.AArch64_S1Translate
  mwt_step

def memObs (s : State) : Std.ExtHashMap Nat (BitVec 8) := s.mem

theorem occLabel_mem (site : Nat) :
    IsaWitness.Std.Kit.Core.ObservationFrame.Preserves memObs
        (ArmFull.occLabel site : SailM ChoiceLabel) :=
      by
  intro s
  simp only [ArmFull.occLabel, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, IsaWitness.Std.Kit.Core.ObservationFrame.stateOf, memObs]

theorem sail_mem_read_mem {n : Nat}
    (req : Mem_read_request n 64 (BitVec 56) (Option TranslationInfo) arm_acc_type) :
    IsaWitness.Std.Kit.Core.ObservationFrame.Preserves memObs
        (ConcurrencyInterfaceV1.sail_mem_read req : SailM _) :=
      by
  intro s
  cases h : (ConcurrencyInterfaceV1.sail_mem_read req : SailM _) s with
  | ok v t =>
    have ht := sail_mem_read_state_eq req s t v h
    rw [ht]; rfl
  | error e t =>
    change (PreSail.sail_mem_read req : SailM _) s = .error e t at h
    rw [PreSail.sail_mem_read_eq] at h
    simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, PreSail.logEvent_apply] at h
    let s' : State :=
        { s with events :=
          s.events.push (.memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag) }
    cases hb : (PreSail.readBytes n req.pa.toNat : SailM _) s' with
    | ok v u => change _ = _ at h; rw [hb] at h; cases h
    | error e' u =>
      change _ = _ at h; rw [hb] at h; cases h
      have hrb : ∀ k addr (st st' : State) (err : Error exception),
          (PreSail.readBytes k addr : SailM _) st = .error err st' → memObs st' = memObs st := by
        intro k; induction k with
        | zero => intro addr st st' err hr; cases hr
        | succ m ih =>
          intro addr st st' err hr
          cases m with
          | zero =>
            rw [PreSail.readBytes.eq_2] at hr
            simp only [Bind.bind, EStateM.bind, PreSail.readByte, get, getThe, MonadStateOf.get,
                       EStateM.get] at hr
            cases hm : st.mem.get? addr with
            | none => simp only [hm, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
                                 EStateM.throw] at hr; cases hr; rfl
            | some b => simp only [hm, pure, EStateM.pure] at hr; cases hr
          | succ m' =>
            rw [PreSail.readBytes.eq_3 addr (m' + 1) (by omega)] at hr
            simp only [Bind.bind, EStateM.bind, PreSail.readByte, get, getThe, MonadStateOf.get,
                       EStateM.get] at hr
            cases hm : st.mem.get? addr with
            | none => simp only [hm, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
                                 EStateM.throw] at hr; cases hr; rfl
            | some b =>
              simp only [hm, pure, EStateM.pure] at hr
              cases hr2 : (PreSail.readBytes (m' + 1) (addr + 1) : SailM _) st with
              | ok v' u' => simp only [hr2] at hr; cases hr
              | error e'' u' => simp only [hr2] at hr; cases hr; exact ih (addr + 1) st _ _ hr2
      exact hrb n req.pa.toNat s' t _ hb

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.occLabel_mem,\
  IsaWitness.Std.Leak.sail_mem_read_mem" in
source_projection_frame checkDebug_mem :
  (fun (va : BitVec 64) (acc : AccessDescriptor) (size : Int) =>
    AArch64_CheckDebug va acc size) using memObs

theorem _root_.MWTLeaf.ArmFull.Functions.AArch64_CheckDebug
    (va : BitVec 64) (acc : AccessDescriptor) (size : Int) :
    MemWriteTrackedAction (ArmFull.Functions.AArch64_CheckDebug va acc size) := ⟨fun s v t h => by
  have hm := checkDebug_mem va acc size s
  have he := checkDebug_events va acc size s
  rw [h] at hm he
  exact MemWriteTracked.of_mem_events_eq hm he, trivial⟩

#scoped_call_slice ArmFull.Functions.AArch64_TranslateAddress
  using MemWriteTrackedAction as MWTLeaf reusing [IsaWitness.Std.Leak.MWTSeed]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 400 by mwt_step

theorem translateAddress_memWriteTracked (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) {s t : State} {ad : AddressDescriptor}
    (h : AArch64_TranslateAddress va acc aligned size s = .ok ad t) :
    MemWriteTracked s t :=
  (MWTLeaf.ArmFull.Functions.AArch64_TranslateAddress va acc aligned size).ok s ad t h


private theorem get_eq_of_memOf_eq_and_dom_eq {m1 m2 : State} {pa : Nat}
    (hm : memOf m1 pa = memOf m2 pa)
    (hdom : m1.mem.get? pa = none ↔ m2.mem.get? pa = none) :
    m1.mem.get? pa = m2.mem.get? pa := by
  unfold memOf at hm
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
    ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?] at hm
  cases h1 : m1.mem.get? pa with
  | none => exact (hdom.mp h1).symm
  | some b1 =>
    cases h2 : m2.mem.get? pa with
    | none =>
      have ht1 := hdom.mpr h2
      rw [h1] at ht1; cases ht1
    | some b2 =>
      rw [h1, h2] at hm
      simp only [Option.getD_some] at hm
      exact congrArg some hm

/-- End-to-end paired-translation theorem under `WalkLeakDetermined Release`:
combines `WalkLeakDetermined`, `translateAddress_preservesAuxFields` (`CycleTranslateAux`),
and `translateAddress_memWriteTracked` (`CycleTranslateDom`) into a single `LowEq D`
preservation theorem with zero auxiliary-field or memory-domain side conditions. -/
theorem translateAddress_lowEq_pair {Release : State → Prop}
    (hwalk : WalkLeakDetermined Release)
    (D : Nat → Prop) (s1 s2 m1 m2 : State)
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    (ad1 ad2 : AddressDescriptor)
    (hrel : Release s1)
    (htlb : Register.__tlb_enabled.get s1.regs = false)
    (hrme : featureAt s1.regs .FEAT_RME = false)
    (hel0 : acc.el = EL0)
    (hlow : LowEq D s1 s2)
    (h1 : AArch64_TranslateAddress va acc aligned size s1 = .ok ad1 m1)
    (h2 : AArch64_TranslateAddress va acc aligned size s2 = .ok ad2 m2)
    (hwalkPub : ∀ pa ∈ (eventDelta s1 m1).flatMap readBytes, ¬ D pa) :
    ad1 = ad2 ∧
      EventsPrefix s1 m1 ∧ EventsPrefix s2 m2 ∧
      (eventDelta s1 m1).map eraseValue = (eventDelta s2 m2).map eraseValue ∧
      LowEq D m1 m2 := by
  have hcs : s1.choiceState = s2.choiceState := by
    simpa using congrArg (fun s : State => s.choiceState) hlow.rest
  have hco : s1.choiceOcc = s2.choiceOcc := by
    simpa using congrArg (fun s : State => s.choiceOcc) hlow.rest
  have hmemRead : ∀ pa ∈ (eventDelta s1 m1).flatMap readBytes, memOf s1 pa = memOf s2 pa :=
    fun pa hpa => memOf_eq_of_get_eq (hlow.mem pa (hwalkPub pa hpa))
  obtain ⟨had, hev, hregs, hcs', hco', hmem'⟩ :=
    hwalk s1 s2 va acc aligned size ad1 ad2 m1 m2 hrel htlb hrme hel0
      hlow.regs hcs hco h1 h2 hmemRead
  have hmwt1 := translateAddress_memWriteTracked va acc aligned size h1
  have hmwt2 := translateAddress_memWriteTracked va acc aligned size h2
  have haux1 := translateAddress_preservesAuxFields va acc aligned size h1
  have haux2 := translateAddress_preservesAuxFields va acc aligned size h2
  have hwb : (eventDelta s1 m1).flatMap writeBytes = (eventDelta s2 m2).flatMap writeBytes := by
    rw [← flatMap_writeBytes_eraseValue, hev, flatMap_writeBytes_eraseValue]
  refine ⟨had, hmwt1.1, hmwt2.1, hev, ⟨hregs, ?_, ?_⟩⟩
  · intro pa hpa
    have hdom : m1.mem.get? pa = none ↔ m2.mem.get? pa = none := by
      rw [hmwt1.2 pa, hmwt2.2 pa, hlow.mem pa hpa, hwb]
    exact get_eq_of_memOf_eq_and_dom_eq (hmem' pa (memOf_eq_of_get_eq (hlow.mem pa hpa))) hdom
  · have htags : m1.tags = m2.tags := by
      have ht : s1.tags = s2.tags := by simp
      rw [haux1.1, haux2.1, ht]
    have hcyc : m1.cycleCount = m2.cycleCount := by
      rw [haux1.2.1, haux2.2.1]; simpa using congrArg (fun s : State => s.cycleCount) hlow.rest
    have hout : m1.sailOutput = m2.sailOutput := by
      rw [haux1.2.2, haux2.2.2]; simpa using congrArg (fun s : State => s.sailOutput) hlow.rest
    cases m1; cases m2
    simp only at htags hcyc hout hcs' hco'
    cases htags; cases hcyc; cases hout; cases hcs'; cases hco'
    rfl



end
end IsaWitness.Std.Leak
