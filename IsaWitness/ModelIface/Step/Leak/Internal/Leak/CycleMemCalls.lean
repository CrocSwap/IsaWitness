/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV2
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemPrim
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CyclePureProg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCalls`: Bridging `WalkLeakDetermined` to
    concrete `Mem.Call` pairs

Connects `WalkLeakDetermined Release` (in `IsaWitness.Std.UserView.Leak.Internal.Leak`) to our
    secret-value explicit
`PhysMemRead`/`PhysMemWrite` primitives (`CycleMemPrim.lean`), discharging:
1. `walkLeak_lowEq_bridge`: lifts `WalkLeakDetermined Release` from `memOf` + `UserContentRegsEq`
   to full `LowEq D` preservation across `AArch64_TranslateAddress`;
2. `walk_readBytes_not_D`: connects the cycle-level `nonDataReadBytes` hypothesis to
   `WalkLeakDetermined`'s walk-read hypothesis;
3. Pure-prefix `LowEq` preservation for `PreSail.occLabel` and `IsFeatureImplemented`;
4. `walk_then_explicit_read_pair` and `walk_then_explicit_write_pair`: end-to-end paired
   `AArch64_TranslateAddress` + `PhysMemRead` / `PhysMemWrite` consuming `WalkLeakDetermined
       Release`
   and `∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa` directly.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate

set_option autoImplicit false

/-! ## 1. `memOf` ↔ `mem.get?` bridge and `nonDataReadBytes` walk projection -/

theorem memOf_eq_of_get_eq {s1 s2 : State} {pa : Nat} (h : s1.mem.get? pa = s2.mem.get? pa) :
    memOf s1 pa = memOf s2 pa := by
  unfold memOf
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
    ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, h]

theorem get_eq_of_memOf_eq_and_dom {s1 s2 t1 t2 : State} {pa : Nat}
    (hs : s1.mem.get? pa = s2.mem.get? pa)
    (hm : memOf t1 pa = memOf t2 pa)
    (hdom1 : s1.mem.get? pa = none ↔ t1.mem.get? pa = none)
    (hdom2 : s2.mem.get? pa = none ↔ t2.mem.get? pa = none) :
    t1.mem.get? pa = t2.mem.get? pa := by
  unfold memOf at hm
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
    ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?] at hm
  cases h1 : t1.mem.get? pa with
  | none =>
    have hs1 : s1.mem.get? pa = none := hdom1.mpr h1
    have hs2 : s2.mem.get? pa = none := hs.symm.trans hs1
    exact (hdom2.mp hs2).symm
  | some b1 =>
    cases h2 : t2.mem.get? pa with
    | none =>
      have hs2 : s2.mem.get? pa = none := hdom2.mpr h2
      have hs1 : s1.mem.get? pa = none := hs.trans hs2
      have ht1 : t1.mem.get? pa = none := hdom1.mp hs1
      rw [h1] at ht1; cases ht1
    | some b2 =>
      rw [h1, h2] at hm
      simp only [Option.getD_some] at hm
      exact congrArg some hm

/-- An event whose reads (if any) are non-explicit (e.g., page-table walk reads). -/
def isNonExplicitEvent (e : Event) : Prop :=
  match e with
  | .memRead _ _ _ k _ => isExplicitV2 k = false
  | _ => True

/-- Every non-explicit event's `readBytes` are contained in `nonDataReadBytes`. -/
theorem readBytes_subset_nonDataReadBytes {L : List Event}
    (hnon : ∀ e ∈ L, isNonExplicitEvent e) :
    ∀ pa ∈ L.flatMap readBytes, pa ∈ nonDataReadBytes L := by
  induction L with
  | nil => intro pa hpa; cases hpa
  | cons e es ih =>
    intro pa hpa
    have he := hnon e List.mem_cons_self
    have hes : ∀ e' ∈ es, isNonExplicitEvent e' :=
      fun e' hm => hnon e' (List.mem_cons_of_mem _ hm)
    simp only [List.flatMap_cons, List.mem_append] at hpa
    cases e with
    | memRead addr n va k v =>
      change isExplicitV2 k = false at he
      have he1 : isExplicit k = false := by
        cases k with
        | AK_explicit _ => simp [isExplicitV2] at he
        | _ => rfl
      simp only [nonDataReadBytes, List.flatMap_cons, he1, List.mem_append]
      rcases hpa with hpa | hpa
      · exact .inl hpa
      · exact .inr (ih hes pa hpa)
    | _ =>
      simp only [readBytes, List.not_mem_nil, false_or] at hpa
      simp only [nonDataReadBytes, List.flatMap_cons, List.nil_append]
      exact ih hes pa hpa

/-- If a walk prefix `s1 → m1` emits only non-explicit reads, then the whole-step
`nonDataReadBytes (eventDelta s1 t1)` hypothesis implies all walk reads avoid `D`. -/
theorem walk_readBytes_not_D {D : Nat → Prop} {s1 m1 t1 : State}
    (hp1a : EventsPrefix s1 m1) (hp1b : EventsPrefix m1 t1)
    (hnon : ∀ e ∈ eventDelta s1 m1,
      isNonExplicitEvent e)
    (hpub : ∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) :
    ∀ pa ∈ (eventDelta s1 m1).flatMap readBytes, ¬ D pa := by
  intro pa hpa
  apply hpub pa
  rw [hp1a.eventDelta_append hp1b, nonDataReadBytes_append]
  exact List.mem_append_left _ (readBytes_subset_nonDataReadBytes hnon pa hpa)


/-- Every non-explicit event's `readBytes` are contained in `nonDataReadBytesV2`. -/
theorem readBytes_subset_nonDataReadBytesV2 {L : List Event}
    (hnon : ∀ e ∈ L, isNonExplicitEvent e) :
    ∀ pa ∈ L.flatMap readBytes, pa ∈ nonDataReadBytesV2 L := by
  induction L with
  | nil => intro pa hpa; cases hpa
  | cons e es ih =>
    intro pa hpa
    have he := hnon e List.mem_cons_self
    have hes : ∀ e' ∈ es, isNonExplicitEvent e' :=
      fun e' hm => hnon e' (List.mem_cons_of_mem _ hm)
    simp only [List.flatMap_cons, List.mem_append] at hpa
    cases e with
    | memRead addr n va k v =>
      change isExplicitV2 k = false at he
      simp only [nonDataReadBytesV2, List.flatMap_cons, he, List.mem_append]
      rcases hpa with hpa | hpa
      · exact .inl hpa
      · exact .inr (ih hes pa hpa)
    | _ =>
      simp only [readBytes, List.not_mem_nil, false_or] at hpa
      simp only [nonDataReadBytesV2, List.flatMap_cons, List.nil_append]
      exact ih hes pa hpa

theorem walk_readBytes_not_D_v2 {D : Nat → Prop} {s1 m1 t1 : State}
    (hp1a : EventsPrefix s1 m1) (hp1b : EventsPrefix m1 t1)
    (hnon : ∀ e ∈ eventDelta s1 m1, isNonExplicitEvent e)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) :
    ∀ pa ∈ (eventDelta s1 m1).flatMap readBytes, ¬ D pa := by
  intro pa hpa
  apply hpub pa
  rw [hp1a.eventDelta_append hp1b, nonDataReadBytesV2_append]
  exact List.mem_append_left _ (readBytes_subset_nonDataReadBytesV2 hnon pa hpa)

/-! ## 2. Bridging `WalkLeakDetermined Release` to `LowEq D` -/

/-- Rest-field invariance of a state transition (`tags`, `cycleCount`, `sailOutput` unchanged). -/
def PreservesAuxFields (s t : State) : Prop :=
  t.tags = s.tags ∧ t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput

/-- Lifts `WalkLeakDetermined Release` from `memOf` + `UserContentRegsEq` to full `LowEq D`
preservation across `AArch64_TranslateAddress`. -/
theorem walkLeak_lowEq_bridge {Release : State → Prop} (hwalk : WalkLeakDetermined Release)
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
    (hwalkPub : ∀ pa ∈ (eventDelta s1 m1).flatMap readBytes, ¬ D pa)
    (haux1 : PreservesAuxFields s1 m1)
    (haux2 : PreservesAuxFields s2 m2)
    (hdom1 : ∀ pa, ¬ D pa → (s1.mem.get? pa = none ↔ m1.mem.get? pa = none))
    (hdom2 : ∀ pa, ¬ D pa → (s2.mem.get? pa = none ↔ m2.mem.get? pa = none)) :
    ad1 = ad2 ∧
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
  refine ⟨had, hev, ⟨hregs, ?_, ?_⟩⟩
  · intro pa hpa
    exact get_eq_of_memOf_eq_and_dom (hlow.mem pa hpa)
      (hmem' pa (memOf_eq_of_get_eq (hlow.mem pa hpa)))
      (hdom1 pa hpa) (hdom2 pa hpa)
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

/-! ## 3. Pure-prefix `LowEq` preservation helpers -/

theorem userContentRegsEq_FeatureImpl {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    r1.FeatureImpl = r2.FeatureImpl := by
  have hc := congrArg Regs.FeatureImpl h
  simpa [userContentOf] using hc.symm

theorem featureAt_eq_of_userContentRegsEq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2)
    (f : Feature) : featureAt r1 f = featureAt r2 f := by
  unfold featureAt
  rw [userContentRegsEq_FeatureImpl h]

theorem occLabel_lowEq (k : Nat) (D : Nat → Prop) (s1 s2 : State) (hlow : LowEq D s1 s2) :
    ∃ l s1' s2',
      (PreSail.occLabel k : SailM ChoiceLabel) s1 = .ok l s1' ∧
      (PreSail.occLabel k : SailM ChoiceLabel) s2 = .ok l s2' ∧
      s1'.events = s1.events ∧ s2'.events = s2.events ∧
      LowEq D s1' s2' := by
  rcases hlow with ⟨hregs, hmem, hrest⟩
  cases s1; cases s2; cases hrest
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, ⟨hregs, hmem, rfl⟩⟩

theorem isFeatureImplemented_lowEq (f : Feature) (D : Nat → Prop) (s1 s2 : State)
    (hlow : LowEq D s1 s2) :
    IsFeatureImplemented f s1 = .ok (featureAt s1.regs f) s1 ∧
    IsFeatureImplemented f s2 = .ok (featureAt s1.regs f) s2 := by
  rw [Exception.isFeatureImplemented_run, Exception.isFeatureImplemented_run,
    featureAt_eq_of_userContentRegsEq hlow.regs f]
  exact ⟨rfl, rfl⟩

/-! ## 4. End-to-end paired translate-then-read and translate-then-write under `WalkLeakDetermined`
    -/

/-- End-to-end paired translate-then-read consuming `WalkLeakDetermined Release` and the cycle-level
`nonDataReadBytes` hypothesis directly. -/
theorem walk_then_explicit_read_pair {Release : State → Prop} (hwalk : WalkLeakDetermined Release)
    (D : Nat → Prop) (s1 m1 t1 s2 m2 t2 : State)
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (n : Nat)
    (ti : Option TranslationInfo)
    (ad1 ad2 : AddressDescriptor) (r1 r2 : PhysMemRetStatus × BitVec (8 * n))
    (hrel : Release s1)
    (htlb : Register.__tlb_enabled.get s1.regs = false)
    (hrme : featureAt s1.regs .FEAT_RME = false)
    (hel0 : acc.el = EL0)
    (hlow : LowEq D s1 s2)
    (htr1 : AArch64_TranslateAddress va acc aligned (n : Int) s1 = .ok ad1 m1)
    (htr2 : AArch64_TranslateAddress va acc aligned (n : Int) s2 = .ok ad2 m2)
    (hp1a : EventsPrefix s1 m1) (hp2a : EventsPrefix s2 m2)
    (hnon : ∀ e ∈ eventDelta s1 m1,
      isNonExplicitEvent e)
    (haux1 : PreservesAuxFields s1 m1) (haux2 : PreservesAuxFields s2 m2)
    (hdom1 : ∀ pa, ¬ D pa → (s1.mem.get? pa = none ↔ m1.mem.get? pa = none))
    (hdom2 : ∀ pa, ¬ D pa → (s2.mem.get? pa = none ↔ m2.mem.get? pa = none))
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (hr1 : PhysMemRead ad1 n acc ti m1 = .ok r1 t1)
    (hr2 : PhysMemRead ad2 n acc ti m2 = .ok r2 t2)
    (hpub : ∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq D t1 t2 := by
  have hp1b : EventsPrefix m1 t1 :=
    (explicit_physMemRead_pair ad1 n acc ti hG hU (fun _ => True) m1 m1 t1 t1 r1 r1
      ⟨UserContentRegsEq.refl _, fun _ h => (h trivial).elim, rfl⟩ hr1 hr1).1
  have hwalkPub := walk_readBytes_not_D hp1a hp1b hnon hpub
  obtain ⟨had, hevWalk, hlowM⟩ :=
    walkLeak_lowEq_bridge hwalk D s1 s2 m1 m2 va acc aligned (n : Int) ad1 ad2
      hrel htlb hrme hel0 hlow htr1 htr2 hwalkPub haux1 haux2 hdom1 hdom2
  exact explicit_translate_then_read_pair ad1 ad2 n acc ti had hG hU D s1 m1 t1 s2 m2 t2 r1 r2
    hp1a hp2a hevWalk hlowM hr1 hr2

/-- End-to-end paired translate-then-write (with arbitrary distinct secret values `v1 ≠ v2`)
consuming `WalkLeakDetermined Release` and the cycle-level `nonDataReadBytes` hypothesis directly.
    -/
theorem walk_then_explicit_write_pair {Release : State → Prop} (hwalk : WalkLeakDetermined Release)
    (D : Nat → Prop) (s1 m1 t1 s2 m2 t2 : State)
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (n : Nat)
    (ti : Option TranslationInfo) (v1 v2 : BitVec (8 * n))
    (ad1 ad2 : AddressDescriptor) (r1 r2 : PhysMemRetStatus)
    (ek : Explicit_access_kind)
    (hak : (write_request acc ti n ad1.vaddress ad1.paddress.address (Sail.BitVec.castWidth v1)).access_kind = Access_kind.AK_explicit ek)
    (hrel : Release s1)
    (htlb : Register.__tlb_enabled.get s1.regs = false)
    (hrme : featureAt s1.regs .FEAT_RME = false)
    (hel0 : acc.el = EL0)
    (hlow : LowEq D s1 s2)
    (htr1 : AArch64_TranslateAddress va acc aligned (n : Int) s1 = .ok ad1 m1)
    (htr2 : AArch64_TranslateAddress va acc aligned (n : Int) s2 = .ok ad2 m2)
    (hp1a : EventsPrefix s1 m1) (hp2a : EventsPrefix s2 m2)
    (hnon : ∀ e ∈ eventDelta s1 m1,
      isNonExplicitEvent e)
    (haux1 : PreservesAuxFields s1 m1) (haux2 : PreservesAuxFields s2 m2)
    (hdom1 : ∀ pa, ¬ D pa → (s1.mem.get? pa = none ↔ m1.mem.get? pa = none))
    (hdom2 : ∀ pa, ¬ D pa → (s2.mem.get? pa = none ↔ m2.mem.get? pa = none))
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (hw1 : PhysMemWrite ad1 n acc ti v1 m1 = .ok r1 t1)
    (hw2 : PhysMemWrite ad2 n acc ti v2 m2 = .ok r2 t2)
    (hpub : ∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) :
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  have hp1b : EventsPrefix m1 t1 :=
    (explicit_physMemWrite_pair ad1 n acc ti v1 v1 ek hak hG hU (fun _ => True) m1 m1 t1 t1 r1 r1
      ⟨UserContentRegsEq.refl _, fun _ h => (h trivial).elim, rfl⟩ hw1 hw1).1
  have hwalkPub := walk_readBytes_not_D hp1a hp1b hnon hpub
  obtain ⟨had, hevWalk, hlowM⟩ :=
    walkLeak_lowEq_bridge hwalk D s1 s2 m1 m2 va acc aligned (n : Int) ad1 ad2
      hrel htlb hrme hel0 hlow htr1 htr2 hwalkPub haux1 haux2 hdom1 hdom2
  exact explicit_translate_then_write_pair ad1 ad2 n acc ti v1 v2 had ek hak hG hU D
    s1 m1 t1 s2 m2 t2 r1 r2 hp1a hp2a hevWalk hlowM hw1 hw2


end IsaWitness.Std.Leak
end
