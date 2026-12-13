/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleDataMem
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemPrim`: Secret-value explicit memory primitives
    for `proof.cycle`

Extends paired physical memory reasoning to **secret-value explicit data** reads and writes
where `s1.mem` and `s2.mem` may differ on `D` (`v1 ≠ v2`):
* `explicit_sail_mem_read_pair`: equal read request `(pa, n, va, access_kind, tag)` produces
  identical events and preserves `LowEq D` even when reading secret bytes in `D`.
* `explicit_sail_mem_write_pair`: equal write metadata `(pa, n, va, .AK_explicit ek, tag)` with
  arbitrary distinct secret payloads `v1, v2` produces equal `eraseValue` events and preserves
  `LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1))`.
* `explicit_physMemRead_pair` & `explicit_physMemWrite_pair`: lift both primitives through
  `PhysMemRead` / `PhysMemWrite` outside model MMIO windows.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

set_option autoImplicit false

/-! ## 1. Low-level `ExtHashMap` and `PreSail.readBytes` state preservation -/

theorem foldl_insert_get?_of_not_mem (updates : List (Nat × BitVec 8))
    (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat)
    (hnot : ∀ w ∈ updates, w.1 ≠ pa) :
    (updates.foldl (fun acc w => acc.insert w.1 w.2) m).get? pa = m.get? pa := by
  induction updates generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    have hne : w.1 ≠ pa := hnot w (List.mem_cons_self ..)
    have hws : ∀ u ∈ ws, u.1 ≠ pa := fun u hu => hnot u (List.mem_cons_of_mem w hu)
    rw [ih (m.insert w.1 w.2) hws]
    simpa [Std.ExtHashMap.get?_eq_getElem?] using
      (Std.ExtHashMap.getElem?_insert (m := m) (k := w.1) (v := w.2) (a := pa)
        |>.trans (by simp [hne]))

theorem ofFn_writes_not_mem {n : Nat} (base pa : Nat) (v : BitVec (8 * n))
    (hnot : pa ∉ List.range' base n) :
    ∀ w ∈ (List.ofFn fun i : Fin n => (base + i.val, v.extractLsb' (8 * i.val) 8)), w.1 ≠ pa := by
  intro w hw heq
  rw [List.mem_ofFn] at hw
  rcases hw with ⟨i, rfl⟩
  apply hnot
  rw [List.mem_range']
  exact ⟨i.val, i.isLt, by omega⟩

private theorem readByte_state_eq (addr : Nat) (s t : State) (b : BitVec 8)
    (h : (PreSail.readByte addr : SailM _) s = .ok b t) : t = s := by
  simp only [PreSail.readByte, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get] at h
  cases hm : s.mem.get? addr with
  | none =>
    simp only [hm, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
    cases h
  | some v =>
    simp only [hm, pure, EStateM.pure] at h
    cases h
    rfl

private theorem readBytes_state_eq (n addr : Nat) (s t : State) (v : BitVec (8 * n) × Option Bool)
    (h : (PreSail.readBytes n addr : SailM _) s = .ok v t) : t = s := by
  induction n generalizing addr s t with
  | zero =>
    cases h; rfl
  | succ k ih =>
    cases k with
    | zero =>
      rw [PreSail.readBytes.eq_2] at h
      simp only [Bind.bind, EStateM.bind] at h
      cases h1 : (PreSail.readByte addr : SailM _) s with
      | error e u => rw [h1] at h; cases h
      | ok b u =>
        have hu := readByte_state_eq addr s u b h1
        subst u; rw [h1] at h
        simp only [pure, EStateM.pure] at h
        cases h; rfl
    | succ m =>
      rw [PreSail.readBytes.eq_3 addr (m + 1) (by omega)] at h
      simp only [Bind.bind, EStateM.bind] at h
      cases h1 : (PreSail.readByte addr : SailM _) s with
      | error e u => rw [h1] at h; cases h
      | ok b u =>
        rw [h1] at h
        have hu := readByte_state_eq addr s u b h1
        subst u
        dsimp only at h
        cases h2 : (PreSail.readBytes (m + 1) (addr + 1) : SailM _) s with
        | error e u2 => rw [h2] at h; cases h
        | ok rest u2 =>
          rw [h2] at h
          have hu2 := ih (addr + 1) s u2 rest h2
          subst u2
          simp only [pure, EStateM.pure] at h
          cases h; rfl

/-! ## 2. Secret-value `PreSail.sail_mem_read` and `PreSail.sail_mem_write` -/

/-- Any successful `PreSail.sail_mem_read` only pushes one `.memRead` event and leaves
`regs`, `mem`, and all other state fields untouched. -/
theorem sail_mem_read_state_eq {n : Nat}
    (req : Mem_read_request n 64 (BitVec 56) (Option TranslationInfo) arm_acc_type)
    (s t : State)
    (out : Sail.Result (BitVec (8 * n) × Option Bool) Fault)
    (hrun : (PreSail.sail_mem_read req : SailM _) s = .ok out t) :
    t = { s with events :=
      s.events.push (.memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag) } := by
  rw [PreSail.sail_mem_read_eq] at hrun
  simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, PreSail.logEvent_apply] at hrun
  cases hb : (PreSail.readBytes n req.pa.toNat : SailM _)
      { s with events := s.events.push (.memRead req.pa.toNat n (req.va.map (·.toNat))
                                        req.access_kind req.tag) } with
  | error e u =>
    rw [hb] at hrun
    cases hrun
  | ok v u =>
    have hu := readBytes_state_eq n req.pa.toNat _ u v hb
    subst hu
    rw [hb] at hrun
    cases hrun
    rfl

/-- Paired `PreSail.sail_mem_read` on possibly-secret bytes in `D`: equal request produces
identical events and preserves `LowEq D` even when `v1 ≠ v2`. -/
theorem explicit_sail_mem_read_pair {n : Nat}
    (req : Mem_read_request n 64 (BitVec 56) (Option TranslationInfo) arm_acc_type)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (v1 v2 : Sail.Result (BitVec (8 * n) × Option Bool) Fault)
    (hlow : LowEq D s1 s2)
    (h1 : (PreSail.sail_mem_read req : SailM _) s1 = .ok v1 t1)
    (h2 : (PreSail.sail_mem_read req : SailM _) s2 = .ok v2 t2) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      eventDelta s1 t1 = [.memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag] ∧
      eventDelta s2 t2 = [.memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag] ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq D t1 t2 := by
  have ht1 := sail_mem_read_state_eq req s1 t1 v1 h1
  have ht2 := sail_mem_read_state_eq req s2 t2 v2 h2
  let ev : Event := .memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag
  have ha1 : t1.events.toList = s1.events.toList ++ [ev] := by
    rw [ht1]; simp [Array.toList_push, ev]
  have ha2 : t2.events.toList = s2.events.toList ++ [ev] := by
    rw [ht2]; simp [Array.toList_push, ev]
  have hd1 : eventDelta s1 t1 = [ev] := eventDelta_of_append ha1
  have hd2 : eventDelta s2 t2 = [ev] := eventDelta_of_append ha2
  refine ⟨EventsPrefix.of_append ha1, EventsPrefix.of_append ha2, hd1, hd2, by rw [hd1, hd2], ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [ht1, ht2]; exact hlow.regs
  · intro pa hnd; rw [ht1, ht2]; exact hlow.mem pa hnd
  · rw [ht1, ht2]; have hr := hlow.rest; cases s1; cases s2; cases hr; rfl

/-- Paired `PreSail.sail_mem_write` on arbitrary distinct secret values `v1, v2`:
equal `(pa, va, access_kind, tag)` with `.AK_explicit ek` produces equal `eraseValue` events
and preserves `LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1))`. -/
theorem explicit_sail_mem_write_pair {n : Nat}
    (req1 req2 : Mem_write_request n 64 (BitVec 56) (Option TranslationInfo) arm_acc_type)
    (v1 v2 : BitVec (8 * n)) (hv1 : req1.value = some v1) (hv2 : req2.value = some v2)
    (ek : Explicit_access_kind) (hak : req1.access_kind = Access_kind.AK_explicit ek)
    (hpa : req1.pa = req2.pa) (hva : req1.va = req2.va)
    (hk : req1.access_kind = req2.access_kind) (htag : req1.tag = req2.tag)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (r1 r2 : Sail.Result (Option Bool) Fault)
    (hlow : LowEq D s1 s2)
    (h1 : (PreSail.sail_mem_write req1 : SailM _) s1 = .ok r1 t1)
    (h2 : (PreSail.sail_mem_write req2 : SailM _) s2 = .ok r2 t2) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  rw [Mem.Store.sailMemWrite_run req1 v1 hv1 s1] at h1
  rw [Mem.Store.sailMemWrite_run req2 v2 hv2 s2] at h2
  cases h1
  cases h2
  let ev1 : Event :=
    .memWrite req1.pa.toNat n (req1.va.map (·.toNat)) req1.access_kind req1.value req1.tag
  let ev2 : Event :=
    .memWrite req2.pa.toNat n (req2.va.map (·.toNat)) req2.access_kind req2.value req2.tag
  let u1 : State :=
    { s1 with events := s1.events.push ev1,
              mem := (List.ofFn fun i : Fin n =>
                      (req1.pa.toNat + i.val, v1.extractLsb' (8 * i.val) 8)).foldl
                (fun m p => m.insert p.1 p.2) s1.mem }
  let u2 : State :=
    { s2 with events := s2.events.push ev2,
              mem := (List.ofFn fun i : Fin n =>
                      (req2.pa.toNat + i.val, v2.extractLsb' (8 * i.val) 8)).foldl
                (fun m p => m.insert p.1 p.2) s2.mem }
  have ha1 : u1.events.toList = s1.events.toList ++ [ev1] := by
    simp [u1, Array.toList_push]
  have ha2 : u2.events.toList = s2.events.toList ++ [ev2] := by
    simp [u2, Array.toList_push]
  have hd1 : eventDelta s1 u1 = [ev1] := eventDelta_of_append ha1
  have hd2 : eventDelta s2 u2 = [ev2] := eventDelta_of_append ha2
  refine ⟨EventsPrefix.of_append ha1, EventsPrefix.of_append ha2, ?_, ?_⟩
  · rw [hd1, hd2]
    simp only [List.map_cons, List.map_nil, ev1, ev2, hpa, hva, hk, htag, eraseValue]
  · refine ⟨hlow.regs, ?_, by have hr := hlow.rest; cases s1; cases s2; cases hr; rfl⟩
    intro pa hnd
    rw [hd1] at hnd
    have hcwb : contentWrittenBytes [ev1] = List.range' req1.pa.toNat n := by
      simp only [ev1, hak, contentWrittenBytes, writeBytes, List.flatMap_cons, List.flatMap_nil,
                 List.append_nil]
    rw [hcwb] at hnd
    have hnotD : ¬ D pa := fun hd => hnd (.inl hd)
    have hnotR1 : pa ∉ List.range' req1.pa.toNat n := fun hr => hnd (.inr hr)
    have hnotR2 : pa ∉ List.range' req2.pa.toNat n := hpa ▸ hnotR1
    dsimp only
    rw [foldl_insert_get?_of_not_mem _ s1.mem pa (ofFn_writes_not_mem _ pa v1 hnotR1)]
    rw [foldl_insert_get?_of_not_mem _ s2.mem pa (ofFn_writes_not_mem _ pa v2 hnotR2)]
    exact hlow.mem pa hnotD

/-! ## 3. Lifting through `PhysMemRead` / `PhysMemWrite` (non-MMIO RAM path) -/

/-- Paired `PhysMemRead` on RAM (outside GIC/UART MMIO): preserves `LowEq D` and produces
identical events even when reading secret bytes in `D`. -/
theorem explicit_physMemRead_pair (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (r1 r2 : PhysMemRetStatus × BitVec (8 * n))
    (hlow : LowEq D s1 s2)
    (h1 : PhysMemRead ad n acc ti s1 = .ok r1 t1)
    (h2 : PhysMemRead ad n acc ti s2 = .ok r2 t2) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq D t1 t2 := by
  have hG' : ((n ≥b 4) &&
      (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
        (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
        Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this, hG, Bool.and_false]
  have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
      (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this, hU]
  have hPM : PhysMemRead ad n acc ti =
      (do
        let w__1 ← ConcurrencyInterfaceV1.sail_mem_read
            (read_request acc ti n ad.vaddress ad.paddress.address)
        pure (match w__1 with
          | Sail.Result.Ok (value, _) => (CreatePhysMemRetStatus Fault.Fault_None, value)
          | Sail.Result.Err statuscode =>
            (CreatePhysMemRetStatus statuscode, Sail.BitVec.castWidth
             (BitVec.zero (Int.toNatChecked (8 * ↑n)))))) := by
    unfold PhysMemRead
    dsimp only
    split
    · next hc => exact absurd (hG'.symm.trans hc) Bool.false_ne_true
    · split
      · next hc => exact absurd (hU'.symm.trans hc) Bool.false_ne_true
      · rfl
  rw [hPM] at h1 h2
  cases o1 :
      (ConcurrencyInterfaceV1.sail_mem_read (read_request acc ti n ad.vaddress ad.paddress.address)
       : SailM _) s1 with
  | error e u =>
    simp only [Bind.bind, EStateM.bind, o1] at h1; cases h1
  | ok v1 u1 =>
    cases o2 :
        (ConcurrencyInterfaceV1.sail_mem_read
         (read_request acc ti n ad.vaddress ad.paddress.address) : SailM _) s2 with
    | error e u =>
      simp only [Bind.bind, EStateM.bind, o2] at h2; cases h2
    | ok v2 u2 =>
      simp only [Bind.bind, EStateM.bind, o1, o2, Pure.pure, EStateM.pure] at h1 h2
      cases h1; cases h2
      obtain ⟨hp1, hp2, _, _, hev, hlow'⟩ :=
        explicit_sail_mem_read_pair (read_request acc ti n ad.vaddress ad.paddress.address)
          D s1 s2 t1 t2 v1 v2 hlow o1 o2
      exact ⟨hp1, hp2, hev, hlow'⟩

/-- Paired `PhysMemWrite` on RAM (outside GIC/UART MMIO) with arbitrary distinct secret values
`v1, v2`: produces equal erased events and preserves `LowEq (D ∪ contentWrittenBytes)`. -/
theorem explicit_physMemWrite_pair (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (v1 v2 : BitVec (8 * n))
    (ek : Explicit_access_kind)
    (hak : (write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v1)).access_kind = Access_kind.AK_explicit ek)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (r1 r2 : PhysMemRetStatus)
    (hlow : LowEq D s1 s2)
    (h1 : PhysMemWrite ad n acc ti v1 s1 = .ok r1 t1)
    (h2 : PhysMemWrite ad n acc ti v2 s2 = .ok r2 t2) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  have hG' : ((n == 4) &&
      (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
        (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
        Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this, hG, Bool.and_false]
  have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
      (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this, hU]
  have hPM (v : BitVec (8 * n)) : PhysMemWrite ad n acc ti v =
      (do
        let w__0 ← ConcurrencyInterfaceV1.sail_mem_write
          (write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v))
        pure (match w__0 with
          | Sail.Result.Ok _ => CreatePhysMemRetStatus Fault.Fault_None
          | Sail.Result.Err statuscode => CreatePhysMemRetStatus statuscode)) := by
    unfold PhysMemWrite
    dsimp only
    split
    · next hc => exact absurd (hG'.symm.trans hc) Bool.false_ne_true
    · split
      · next hc => exact absurd (hU'.symm.trans hc) Bool.false_ne_true
      · rfl
  rw [hPM v1] at h1
  rw [hPM v2] at h2
  cases o1 : (ConcurrencyInterfaceV1.sail_mem_write
      (write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v1)) : SailM
          _) s1 with
  | error e u =>
    simp only [Bind.bind, EStateM.bind, o1] at h1; cases h1
  | ok res1 u1 =>
    cases o2 : (ConcurrencyInterfaceV1.sail_mem_write
        (write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v2)) : SailM
            _) s2 with
    | error e u =>
      simp only [Bind.bind, EStateM.bind, o2] at h2; cases h2
    | ok res2 u2 =>
      simp only [Bind.bind, EStateM.bind, o1, o2, Pure.pure, EStateM.pure] at h1 h2
      cases h1; cases h2
      exact explicit_sail_mem_write_pair
        (write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v1))
        (write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v2))
        (Sail.BitVec.castWidth v1) (Sail.BitVec.castWidth v2)
        rfl rfl ek hak rfl rfl rfl rfl D s1 s2 t1 t2 res1 res2 hlow o1 o2

/-! ## 4. Composing `WalkLeakDetermined` with explicit `PhysMemRead` / `PhysMemWrite` -/

/-- Paired translate-then-read step: given equal `AddressDescriptor` and equal erased walk events
from `AArch64_TranslateAddress` (e.g. via `WalkLeakDetermined Release`) preserving `LowEq D`,
followed by `PhysMemRead` on RAM (even reading secret bytes in `D`), the combined step preserves
`EventsPrefix`, produces equal erased events, and preserves `LowEq D`. -/
theorem explicit_translate_then_read_pair (ad1 ad2 : AddressDescriptor) (n : Nat)
    (acc : AccessDescriptor) (ti : Option TranslationInfo)
    (had : ad1 = ad2)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (D : Nat → Prop) (s1 m1 t1 s2 m2 t2 : State)
    (r1 r2 : PhysMemRetStatus × BitVec (8 * n))
    (hp1a : EventsPrefix s1 m1) (hp2a : EventsPrefix s2 m2)
    (hevWalk : (eventDelta s1 m1).map eraseValue = (eventDelta s2 m2).map eraseValue)
    (hlowM : LowEq D m1 m2)
    (h1 : PhysMemRead ad1 n acc ti m1 = .ok r1 t1)
    (h2 : PhysMemRead ad2 n acc ti m2 = .ok r2 t2) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq D t1 t2 := by
  subst had
  obtain ⟨hp1b, hp2b, hevR, hlowT⟩ :=
    explicit_physMemRead_pair ad1 n acc ti hG hU D m1 m2 t1 t2 r1 r2 hlowM h1 h2
  refine ⟨hp1a.trans hp1b, hp2a.trans hp2b, ?_, hlowT⟩
  rw [hp1a.eventDelta_append hp1b, hp2a.eventDelta_append hp2b,
    eraseValue_append, eraseValue_append, hevWalk, hevR]

/-- Paired translate-then-write step with arbitrary distinct secret values `v1, v2`: given equal
`AddressDescriptor` and equal erased walk events from `AArch64_TranslateAddress` (e.g. via
`WalkLeakDetermined Release`) preserving `LowEq D`, followed by `PhysMemWrite` on RAM, the
combined step preserves `EventsPrefix`, produces equal erased events, and preserves
`LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1))`. -/
theorem explicit_translate_then_write_pair (ad1 ad2 : AddressDescriptor) (n : Nat)
    (acc : AccessDescriptor) (ti : Option TranslationInfo) (v1 v2 : BitVec (8 * n))
    (had : ad1 = ad2)
    (ek : Explicit_access_kind)
    (hak : (write_request acc ti n ad1.vaddress ad1.paddress.address (Sail.BitVec.castWidth v1)).access_kind = Access_kind.AK_explicit ek)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (D : Nat → Prop) (s1 m1 t1 s2 m2 t2 : State)
    (r1 r2 : PhysMemRetStatus)
    (hp1a : EventsPrefix s1 m1) (hp2a : EventsPrefix s2 m2)
    (hevWalk : (eventDelta s1 m1).map eraseValue = (eventDelta s2 m2).map eraseValue)
    (hlowM : LowEq D m1 m2)
    (h1 : PhysMemWrite ad1 n acc ti v1 m1 = .ok r1 t1)
    (h2 : PhysMemWrite ad2 n acc ti v2 m2 = .ok r2 t2) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  subst had
  obtain ⟨hp1b, hp2b, hevW, hlowT⟩ :=
    explicit_physMemWrite_pair ad1 n acc ti v1 v2 ek hak hG hU D m1 m2 t1 t2 r1 r2 hlowM h1 h2
  refine ⟨hp1a.trans hp1b, hp2a.trans hp2b, ?_, ?_⟩
  · rw [hp1a.eventDelta_append hp1b, hp2a.eventDelta_append hp2b,
      eraseValue_append, eraseValue_append, hevWalk, hevW]
  · refine hlowT.mono ?_
    intro pa hpa
    rcases hpa with hpa | hpa
    · exact .inl hpa
    · right
      rw [hp1a.eventDelta_append hp1b, contentWrittenBytes_append]
      exact List.mem_append_right _ hpa


end IsaWitness.Std.Leak
end
