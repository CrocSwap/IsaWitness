/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemHeadVA
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises
public import IsaWitness.Std.Model.BtiStep
public import IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemHeadVA
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemProg

public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemControl`: Core paired `Prog` combinators for `.explicitDataMem`

Defines `FormStepSoundOnV2`, `DataMemStep`, `DataMemStepReach`, `DataMemFormEntry`, `ProgReach`,
and `ProgPairV2`, together with structural combinators over every `Prog` constructor (including
`Mem.Call` head-VA extraction via `CycleDataMemHeadVA` and discharge via `releaseMemCallPairSound`)
and `BtiStep`/`EodCases` form-level lifters.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! ## 1. Layered V2 `FormStepSoundOnV2` and `DataMemFormEntry` -/

/-- Layered V2 paired-cycle soundness (using `nonDataReadBytesV2` and `dataVATraceV2`, covering
both GPR `.AK_explicit` and ASIMD `.AK_arch (.SAcc_ASIMD _)` explicit accesses). -/
def FormStepSoundOnV2 {form : Form} (row : FormClassRow) (W : FormWitness form)
    (entry : W.spec.Fields → State → State → Prop) : Prop :=
  row = classifyForm W ∧
  ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases →
    ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
      ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State),
        ProgSafeOn (fun s => s = s1) (c.prog real x) →
        ProgSafeOn (fun s => s = s2) (c.prog real x) →
        entry x s1 s2 →
        LowEq D s1 s2 →
        (c.prog real x).run s1 = .ok () t1 →
        (c.prog real x).run s2 = .ok () t2 →
        (∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) →
        dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2) →
        maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
        t1.regs._PC = t2.regs._PC →
        (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
          LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

/-- One elementary state transition occurring inside an `.explicitDataMem` `Prog`:
a `MemSingleStep`, a user-content `setRegs`, a decode `SEE` write,
an `AArch64_SetExclusiveMonitors` call, or an `AArch64_ExclusiveMonitorsPass` call. -/
def DataMemStep (a b : State) : Prop :=
  MemSingleStep a b ∨
  (b.mem = a.mem ∧ ∃ (fp : Footprint) (g : Regs → Regs),
    fp.Frames g ∧ (∀ l ∈ fp, isUserContentFootprintLoc l = true) ∧ b.regs = g a.regs) ∨
  (b.mem = a.mem ∧ ∃ see : Int, b.regs = Register.SEE.set see a.regs) ∨
  (∃ (va : BitVec 64) (sz : Int), AArch64_SetExclusiveMonitors va sz a = .ok () b) ∨
  (∃ (va : BitVec 64) (sz : Int) (pass : Bool), AArch64_ExclusiveMonitorsPass va sz a = .ok pass b)

/-- Reflexive-transitive closure of `DataMemStep`. -/
def DataMemStepReach (s t : State) : Prop :=
  ∀ (P : State → State → Prop),
    (∀ u, P u u) →
    (∀ a b c, DataMemStep a b → P b c → P a c) →
    P s t

theorem DataMemStepReach.refl (s : State) : DataMemStepReach s s :=
  fun _ hrefl _ => hrefl s

theorem DataMemStepReach.step {s u t : State} (hs : DataMemStep s u) (hr : DataMemStepReach u t) :
    DataMemStepReach s t :=
  fun P hrefl hstep => hstep s u t hs (hr P hrefl hstep)

theorem DataMemStepReach.trans {s u t : State} (h1 : DataMemStepReach s u) (h2 : DataMemStepReach u t) :
    DataMemStepReach s t :=
  h1 (fun a b => DataMemStepReach b t → DataMemStepReach a t) (fun _ h => h)
    (fun _ _ _ hs ih h => .step hs (ih h)) h2

theorem DataMemStepReach.of_memSingleReach {s t : State} (h : MemSingleReach s t) :
    DataMemStepReach s t :=
  h DataMemStepReach DataMemStepReach.refl (fun _ _ _ hs hr => .step (.inl hs) hr)

/-- Entry condition for explicit data-memory forms: `DataMemRelease` holds at `s` and across
every `DataMemStepReach` state, and data bytes written in an earlier sub-step never overlap
non-data walk reads of a later sub-step. -/
def DataMemFormEntry (s : State) : Prop :=
  (∀ u, DataMemStepReach s u → DataMemRelease u) ∧
  (∀ u1 u2 u3,
    DataMemStepReach s u1 → DataMemStepReach u1 u2 → DataMemStepReach u2 u3 →
    ∀ pa ∈ contentWrittenBytes (eventDelta u1 u2),
      pa ∉ nonDataReadBytesV2 (eventDelta u2 u3))

theorem DataMemFormEntry.release {s : State} (h : DataMemFormEntry s) : DataMemRelease s :=
  h.1 s (.refl s)

theorem DataMemFormEntry.afterReach {s t : State} (h : DataMemFormEntry s) (hr : DataMemStepReach s t) :
    DataMemFormEntry t :=
  ⟨fun u hu => h.1 u (hr.trans hu),
   fun a b c ha hb hc => h.2 a b c (hr.trans ha) hb hc⟩

theorem DataMemFormEntry.noDataInLaterWalk {s u1 u2 u3 : State} (h : DataMemFormEntry s)
    (h1 : DataMemStepReach s u1) (h2 : DataMemStepReach u1 u2) (h3 : DataMemStepReach u2 u3) :
    ∀ pa ∈ contentWrittenBytes (eventDelta u1 u2), pa ∉ nonDataReadBytesV2 (eventDelta u2 u3) :=
  h.2 u1 u2 u3 h1 h2 h3

/-! ## 2. Single-state `ProgReach` and paired `ProgPairV2` combinators -/

/-- Single-state reachability & event-prefix discipline for a `Prog`. -/
def ProgReach (p : Prog) : Prop :=
  ∀ s t, DataMemFormEntry s → p.run s = .ok () t → DataMemStepReach s t ∧ EventsPrefix s t

/-- Paired V2 soundness for two `Prog`s `(p1, p2)` under `DataMemFormEntry s1` and `DataMemFormEntry s2`. -/
def ProgPairV2 (p1 p2 : Prog) : Prop :=
  ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State),
    DataMemFormEntry s1 →
    DataMemFormEntry s2 →
    LowEq D s1 s2 →
    p1.run s1 = .ok () t1 →
    p2.run s2 = .ok () t2 →
    (∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) →
    dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2) →
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

private theorem lowEq_bump {D : Nat → Prop} (k : Nat) {s1 s2 : State} (hlow : LowEq D s1 s2) :
    LowEq D (bumpState k s1) (bumpState k s2) := by
  have hr := hlow.rest
  cases s1; cases s2; cases hr
  exact ⟨hlow.regs, hlow.mem, rfl⟩

private theorem lowEq_skipState {D : Nat → Prop} (ks : List Nat) {s1 s2 : State} (hlow : LowEq D s1 s2) :
    LowEq D (skipState ks s1) (skipState ks s2) := by
  induction ks generalizing s1 s2 with
  | nil => exact hlow
  | cons k ks ih => exact ih (lowEq_bump k hlow)

private theorem skipState_preserves_rme (ks : List Nat) (s : State) :
    (skipState ks s).regs = s.regs ∧ (skipState ks s).mem = s.mem ∧ (skipState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

private theorem lowEq_see {D : Nat → Prop} (see : Int) {s1 s2 : State} (hlow : LowEq D s1 s2) :
    LowEq D { s1 with regs := Register.SEE.set see s1.regs } { s2 with regs := Register.SEE.set see s2.regs } := by
  refine ⟨?_, hlow.mem, ?_⟩
  · have eq := congrArg (Register.SEE.set see) hlow.regs
    simpa [UserContentRegsEq, userContentOf, Register.SEE, Regs.ref_Int] using eq
  · have hr := hlow.rest; cases s1; cases s2; cases hr; rfl

private theorem frames_id (fp : Footprint) : fp.Frames id := by
  intro r; simp only [Footprint.restore, id]
  induction fp with
  | nil => rfl
  | cons l ls ih => simp only [List.foldl_cons, IsaWitness.Std.UserView.LocAlg.copy_self, ih]

private theorem lowEq_setRegs_user {D : Nat → Prop} {fp1 fp2 : Footprint} {g1 g2 : Regs → Regs}
    (hfr1 : fp1.Frames g1) (hfr2 : fp2.Frames g2)
    (hfp1 : ∀ l ∈ fp1, isUserContentFootprintLoc l = true)
    (hfp2 : ∀ l ∈ fp2, isUserContentFootprintLoc l = true)
    {s1 s2 : State} (hlow : LowEq D s1 s2) :
    LowEq D { s1 with regs := g1 s1.regs } { s2 with regs := g2 s2.regs } := by
  refine ⟨?_, hlow.mem, ?_⟩
  · have h1 := frames_userContent_preserves hfr1 (frames_id fp1) hfp1 (UserContentRegsEq.refl s1.regs)
    have h2 := frames_userContent_preserves (frames_id fp2) hfr2 hfp2 (UserContentRegsEq.refl s2.regs)
    exact h1.trans (hlow.regs.trans h2)
  · have hr := hlow.rest; cases s1; cases s2; cases hr; rfl

private theorem head?_va_eq {va1 va2 : BitVec 64} {k1 k2 : Nat} {b : Bool}
    {l1 l2 : List (Option Nat × Nat × Bool)}
    (heq : l1 = l2)
    (h1 : l1.head? = some (some va1.toNat, k1, b))
    (h2 : l2.head? = some (some va2.toNat, k2, b)) :
    va1 = va2 := by
  rw [heq] at h1
  rw [h1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  exact BitVec.eq_of_toNat_eq h2.1

/-! ### `ProgReach` combinators -/

theorem pr_done : ProgReach .done :=
  fun s t _ h => by simp [Prog.run_done] at h; cases h; exact ⟨.refl _, EventsPrefix.refl _⟩

theorem pr_raise {e : State → ArmFull.exception} : ProgReach (.raise e) :=
  fun _ _ _ h => by simp [Prog.run_raise] at h

theorem pr_bump (n : Nat) {k : Prog} (hk : ProgReach k) : ProgReach (.bump n k) :=
  fun s t hent h => by
    rw [Prog.run_bump] at h
    have hstep : DataMemStep s (bumpState n s) := .inl (.pure_rm rfl rfl)
    obtain ⟨hr, hp⟩ := hk (bumpState n s) t (hent.afterReach (.step hstep (.refl _))) h
    exact ⟨.step hstep hr, hp⟩

theorem pr_skip (ks : Regs → List Nat) {k : Prog} (hk : ProgReach k) : ProgReach (.skip ks k) :=
  fun s t hent h => by
    rw [Prog.run_skip] at h
    obtain ⟨hr_u, hm_u, he_u⟩ := skipState_preserves_rme (ks s.regs) s
    have hstep : DataMemStep s (skipState (ks s.regs) s) := .inl (.pure_rm hr_u hm_u)
    obtain ⟨hr, hp⟩ := hk _ t (hent.afterReach (.step hstep (.refl _))) h
    exact ⟨.step hstep hr, (EventsPrefix.of_eq he_u).trans hp⟩

theorem pr_setRegs_user {g : State → Regs → Regs} {fp : Footprint} {hfr : ∀ s, fp.Frames (g s)}
    (hfp : ∀ l ∈ fp, isUserContentFootprintLoc l = true) {k : Prog} (hk : ProgReach k) :
    ProgReach (.setRegs g fp hfr k) :=
  fun s t hent h => by
    rw [Prog.run_setRegs] at h
    have hstep : DataMemStep s { s with regs := g s s.regs } :=
      .inr (.inl ⟨rfl, fp, g s, hfr s, hfp, rfl⟩)
    obtain ⟨hr, hp⟩ := hk _ t (hent.afterReach (.step hstep (.refl _))) h
    exact ⟨.step hstep hr, hp⟩

theorem pr_setRegs_see (see : Int) {fp : Footprint} {hfr : ∀ _ : State, fp.Frames (Register.SEE.set see)}
    {k : Prog} (hk : ProgReach k) :
    ProgReach (.setRegs (fun _ => Register.SEE.set see) fp hfr k) :=
  fun s t hent h => by
    rw [Prog.run_setRegs] at h
    have hstep : DataMemStep s { s with regs := Register.SEE.set see s.regs } :=
      .inr (.inr (.inl ⟨rfl, see, rfl⟩))
    obtain ⟨hr, hp⟩ := hk _ t (hent.afterReach (.step hstep (.refl _))) h
    exact ⟨.step hstep hr, hp⟩

theorem pr_peek {α : Type} (f : Regs → α) {k : α → Prog} (hk : ∀ v, ProgReach (k v)) :
    ProgReach (.peek f k) :=
  fun s t hent h => by rw [Prog.run_peek] at h; exact hk (f s.regs) s t hent h

theorem pr_choose {α : Type} (n : Nat) (u : Undef α) (hu : u.Safe)
    {k : α → Prog} (hk : ∀ v, ProgReach (k v)) :
    ProgReach (.choose n u k) :=
  fun s t hent h => by
    rw [Prog.run_choose] at h
    obtain ⟨v, hv⟩ := undef_pure u hu (nextLabel n s) (bumpState n s)
    rw [hv] at h
    have hstep : DataMemStep s (bumpState n s) := .inl (.pure_rm rfl rfl)
    obtain ⟨hr, hp⟩ := hk v (bumpState n s) t (hent.afterReach (.step hstep (.refl _))) h
    exact ⟨.step hstep hr, hp⟩

theorem pr_test (c : State → Bool) {t e : Prog} (ht : ProgReach t) (he : ProgReach e) :
    ProgReach (.test c t e) :=
  fun s u hent h => by
    rw [Prog.run_test] at h
    cases hc : c s <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    · exact he s u hent h
    · exact ht s u hent h

theorem pr_test_false_of_entry (c : State → Bool)
    (hfalse : ∀ s, DataMemFormEntry s → c s = false) {t e : Prog} (he : ProgReach e) :
    ProgReach (.test c t e) :=
  fun s u hent h => by
    rw [Prog.run_test, hfalse s hent] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact he s u hent h

theorem pr_call_noOk {α : Type} (c : State → Call α) (hno : ∀ s a t, (c s).run s ≠ .ok a t)
    (k : α → Prog) : ProgReach (.call c k) :=
  fun s t _ h => by
    rw [Prog.run_call] at h
    cases oc : (c s).run s with
    | error _ _ => rw [oc] at h; cases h
    | ok v u => exact (hno s v u oc).elim

theorem pr_call_mem_read (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    {k : BitVec (sz * 8) → Prog} (hk : ∀ v, ProgReach (k v)) :
    ProgReach (.call (fun _ => .mem (.read va sz acc)) k) :=
  fun s t hent h => by
    rw [Prog.run_call] at h
    cases oc : (Call.mem (Mem.Call.read va sz acc)).run s with
    | error _ _ => rw [oc] at h; cases h
    | ok v u =>
      rw [oc] at h
      change Mem_read va sz acc s = .ok v u at oc
      unfold Mem_read at oc
      obtain ⟨_, sa, oa, oc⟩ := bind_ok_elim oc
      obtain ⟨_, hsa⟩ := assert_ok_elim _ _ oa; subst sa
      simp only [Functor.map, EStateM.map] at oc
      cases om : Mem_read__2 va sz acc false false s with
      | error _ _ => rw [om] at oc; cases oc
      | ok w u' =>
        rw [om] at oc; cases oc
        obtain ⟨hrm, hpu, _⟩ := memRead2_head_va_reaches va sz acc false hel hrelAcc s u w hent.release om
        have hru : DataMemStepReach s u := .of_memSingleReach hrm
        obtain ⟨hrt, hpt⟩ := hk (Sail.BitVec.castWidth w) u t (hent.afterReach hru) h
        exact ⟨hru.trans hrt, hpu.trans hpt⟩

theorem pr_call_mem_readP (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (p : Bool)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    {k : BitVec (sz * 8) → Prog} (hk : ∀ v, ProgReach (k v)) :
    ProgReach (.call (fun _ => .mem (.readP va sz acc p)) k) :=
  fun s t hent h => by
    rw [Prog.run_call] at h
    cases oc : (Call.mem (Mem.Call.readP va sz acc p)).run s with
    | error _ _ => rw [oc] at h; cases h
    | ok v u =>
      rw [oc] at h
      change Mem_read__1 va sz acc p s = .ok v u at oc
      unfold Mem_read__1 at oc
      obtain ⟨_, sa, oa, oc⟩ := bind_ok_elim oc
      obtain ⟨_, hsa⟩ := assert_ok_elim _ _ oa; subst sa
      simp only [Functor.map, EStateM.map] at oc
      cases om : Mem_read__2 va sz acc p false s with
      | error _ _ => rw [om] at oc; cases oc
      | ok w u' =>
        rw [om] at oc; cases oc
        obtain ⟨hrm, hpu, _⟩ := memRead2_head_va_reaches va sz acc p hel hrelAcc s u w hent.release om
        have hru : DataMemStepReach s u := .of_memSingleReach hrm
        obtain ⟨hrt, hpt⟩ := hk (Sail.BitVec.castWidth w) u t (hent.afterReach hru) h
        exact ⟨hru.trans hrt, hpu.trans hpt⟩

theorem pr_call_mem_write (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (w : BitVec (sz * 8))
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    {k : Unit → Prog} (hk : ∀ v, ProgReach (k v)) :
    ProgReach (.call (fun _ => .mem (.write va sz acc w)) k) :=
  fun s t hent h => by
    rw [Prog.run_call] at h
    cases oc : (Call.mem (Mem.Call.write va sz acc w)).run s with
    | error _ _ => rw [oc] at h; cases h
    | ok v u =>
      rw [oc] at h
      change Mem_set__2 va sz acc false false (Sail.BitVec.castWidth w) s = .ok () u at oc
      obtain ⟨hrm, hpu, _⟩ := memSet2_head_va_reaches va sz acc false (Sail.BitVec.castWidth w) hel hrelAcc s u hent.release oc
      have hru : DataMemStepReach s u := .of_memSingleReach hrm
      obtain ⟨hrt, hpt⟩ := hk () u t (hent.afterReach hru) h
      exact ⟨hru.trans hrt, hpu.trans hpt⟩

theorem pr_call_mem_writeP (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (p : Bool) (w : BitVec (sz * 8))
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    {k : Unit → Prog} (hk : ∀ v, ProgReach (k v)) :
    ProgReach (.call (fun _ => .mem (.writeP va sz acc p w)) k) :=
  fun s t hent h => by
    rw [Prog.run_call] at h
    cases oc : (Call.mem (Mem.Call.writeP va sz acc p w)).run s with
    | error _ _ => rw [oc] at h; cases h
    | ok v u =>
      rw [oc] at h
      change Mem_set__2 va sz acc p false (Sail.BitVec.castWidth w) s = .ok () u at oc
      obtain ⟨hrm, hpu, _⟩ := memSet2_head_va_reaches va sz acc p (Sail.BitVec.castWidth w) hel hrelAcc s u hent.release oc
      have hru : DataMemStepReach s u := .of_memSingleReach hrm
      obtain ⟨hrt, hpt⟩ := hk () u t (hent.afterReach hru) h
      exact ⟨hru.trans hrt, hpu.trans hpt⟩

theorem pr_call_setExcl (va : BitVec 64) (sz : Int) {k : Unit → Prog} (hk : ∀ v, ProgReach (k v)) :
    ProgReach (.call (fun _ => .mem (.setExclusive va sz)) k) :=
  fun s t hent h => by
    rw [Prog.run_call] at h
    cases oc : (Call.mem (Mem.Call.setExclusive va sz)).run s with
    | error _ _ => rw [oc] at h; cases h
    | ok v u =>
      rw [oc] at h
      change AArch64_SetExclusiveMonitors va sz s = .ok () u at oc
      have hpu := (setExclusive_events_clean va sz s u hent.release oc).1
      have hru : DataMemStepReach s u := .step (.inr (.inr (.inr (.inl ⟨va, sz, oc⟩)))) (.refl _)
      obtain ⟨hrt, hpt⟩ := hk () u t (hent.afterReach hru) h
      exact ⟨hru.trans hrt, hpu.trans hpt⟩

theorem pr_call_exclPass (va : BitVec 64) (sz : Int) {k : Bool → Prog} (hk : ∀ v, ProgReach (k v)) :
    ProgReach (.call (fun _ => .mem (.exclusivePass va sz)) k) :=
  fun s t hent h => by
    rw [Prog.run_call] at h
    cases oc : (Call.mem (Mem.Call.exclusivePass va sz)).run s with
    | error _ _ => rw [oc] at h; cases h
    | ok pass u =>
      rw [oc] at h
      change AArch64_ExclusiveMonitorsPass va sz s = .ok pass u at oc
      have hpu := (exclusivePass_events_clean va sz s u pass hent.release oc).1
      have hru : DataMemStepReach s u := .step (.inr (.inr (.inr (.inr ⟨va, sz, pass, oc⟩)))) (.refl _)
      obtain ⟨hrt, hpt⟩ := hk pass u t (hent.afterReach hru) h
      exact ⟨hru.trans hrt, hpu.trans hpt⟩

/-! ### `ProgPairV2` combinators -/

theorem pp_done : ProgPairV2 .done .done :=
  fun _ s1 s2 _ _ _ _ hlow h1 h2 _ _ => by
    simp [Prog.run_done] at h1 h2
    cases h1; cases h2
    exact ⟨by simp [eventDelta], LowEq.mono (fun _ h => .inl h) hlow⟩

theorem pp_raise {e1 e2 : State → ArmFull.exception} : ProgPairV2 (.raise e1) (.raise e2) :=
  fun _ _ _ _ _ _ _ _ h1 _ _ _ => by simp [Prog.run_raise] at h1

theorem pp_bump (n : Nat) {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (.bump n k1) (.bump n k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_bump] at h1 h2
    have hstep1 : DataMemStep s1 (bumpState n s1) := .inl (.pure_rm rfl rfl)
    have hstep2 : DataMemStep s2 (bumpState n s2) := .inl (.pure_rm rfl rfl)
    exact hk D (bumpState n s1) (bumpState n s2) t1 t2
      (hent1.afterReach (.step hstep1 (.refl _))) (hent2.afterReach (.step hstep2 (.refl _)))
      (lowEq_bump n hlow) h1 h2 hpub hva

theorem pp_skip {ks1 ks2 : Regs → List Nat}
    (hks : ∀ r1 r2, UserContentRegsEq r1 r2 → ks1 r1 = ks2 r2)
    {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (.skip ks1 k1) (.skip ks2 k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_skip] at h1 h2
    rw [← hks s1.regs s2.regs hlow.regs] at h2
    obtain ⟨hr1, hm1, he1⟩ := skipState_preserves_rme (ks1 s1.regs) s1
    obtain ⟨hr2, hm2, he2⟩ := skipState_preserves_rme (ks1 s1.regs) s2
    have hstep1 : DataMemStep s1 (skipState (ks1 s1.regs) s1) := .inl (.pure_rm hr1 hm1)
    have hstep2 : DataMemStep s2 (skipState (ks1 s1.regs) s2) := .inl (.pure_rm hr2 hm2)
    have hd1 : eventDelta s1 t1 = eventDelta (skipState (ks1 s1.regs) s1) t1 := by simp [eventDelta, he1]
    have hd2 : eventDelta s2 t2 = eventDelta (skipState (ks1 s1.regs) s2) t2 := by simp [eventDelta, he2]
    rw [hd1] at hpub hva ⊢; rw [hd2] at hva ⊢
    exact hk D _ _ t1 t2 (hent1.afterReach (.step hstep1 (.refl _)))
      (hent2.afterReach (.step hstep2 (.refl _))) (lowEq_skipState (ks1 s1.regs) hlow) h1 h2 hpub hva

theorem pp_setRegs_user {g1 g2 : State → Regs → Regs} {fp1 fp2 : Footprint}
    {hfr1 : ∀ s, fp1.Frames (g1 s)} {hfr2 : ∀ s, fp2.Frames (g2 s)}
    (hfp1 : ∀ l ∈ fp1, isUserContentFootprintLoc l = true)
    (hfp2 : ∀ l ∈ fp2, isUserContentFootprintLoc l = true)
    {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (.setRegs g1 fp1 hfr1 k1) (.setRegs g2 fp2 hfr2 k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_setRegs] at h1 h2
    have hstep1 : DataMemStep s1 { s1 with regs := g1 s1 s1.regs } :=
      .inr (.inl ⟨rfl, fp1, g1 s1, hfr1 s1, hfp1, rfl⟩)
    have hstep2 : DataMemStep s2 { s2 with regs := g2 s2 s2.regs } :=
      .inr (.inl ⟨rfl, fp2, g2 s2, hfr2 s2, hfp2, rfl⟩)
    exact hk D { s1 with regs := g1 s1 s1.regs } { s2 with regs := g2 s2 s2.regs } t1 t2
      (hent1.afterReach (.step hstep1 (.refl _))) (hent2.afterReach (.step hstep2 (.refl _)))
      (lowEq_setRegs_user (hfr1 s1) (hfr2 s2) hfp1 hfp2 hlow) h1 h2 hpub hva

theorem pp_setRegs_see (see : Int) {fp : Footprint} {hfr : ∀ _ : State, fp.Frames (Register.SEE.set see)}
    {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (.setRegs (fun _ => Register.SEE.set see) fp hfr k1)
      (.setRegs (fun _ => Register.SEE.set see) fp hfr k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_setRegs] at h1 h2
    have hstep1 : DataMemStep s1 { s1 with regs := Register.SEE.set see s1.regs } :=
      .inr (.inr (.inl ⟨rfl, see, rfl⟩))
    have hstep2 : DataMemStep s2 { s2 with regs := Register.SEE.set see s2.regs } :=
      .inr (.inr (.inl ⟨rfl, see, rfl⟩))
    exact hk D { s1 with regs := Register.SEE.set see s1.regs } { s2 with regs := Register.SEE.set see s2.regs } t1 t2
      (hent1.afterReach (.step hstep1 (.refl _))) (hent2.afterReach (.step hstep2 (.refl _)))
      (lowEq_see see hlow) h1 h2 hpub hva

theorem pp_peek_pub {α : Type} {f1 f2 : Regs → α}
    (hf : ∀ r1 r2, UserContentRegsEq r1 r2 → f1 r1 = f2 r2)
    {k1 k2 : α → Prog} (hk : ∀ v, ProgPairV2 (k1 v) (k2 v)) :
    ProgPairV2 (.peek f1 k1) (.peek f2 k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_peek] at h1 h2
    rw [← hf s1.regs s2.regs hlow.regs] at h2
    exact hk (f1 s1.regs) D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva

theorem pp_peek_any {α : Type} (f1 f2 : Regs → α)
    {k1 k2 : α → Prog} (hk : ∀ v1 v2, ProgPairV2 (k1 v1) (k2 v2)) :
    ProgPairV2 (.peek f1 k1) (.peek f2 k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_peek] at h1 h2
    exact hk (f1 s1.regs) (f2 s2.regs) D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva

theorem pp_peek_entry {α : Type} (f : Regs → α)
    {k1 k2 : α → Prog}
    (hf : ∀ r1 r2, UserContentRegsEq r1 r2 → f r1 = f r2)
    (hk : ∀ (r : Regs), (Register.PSTATE.get r).EL = EL0 → ProgPairV2 (k1 (f r)) (k2 (f r))) :
    ProgPairV2 (.peek f k1) (.peek f k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_peek] at h1 h2
    rw [← hf s1.regs s2.regs hlow.regs] at h2
    exact hk s1.regs hent1.release.ctrl.atEL0 D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva

theorem pp_choose {α : Type} (n : Nat) (u : Undef α) (hu : u.Safe)
    (hdet : ∀ D l (a b : State) v1 v2, LowEq D a b →
      u.run l a = .ok v1 a → u.run l b = .ok v2 b → v1 = v2)
    {k1 k2 : α → Prog} (hk : ∀ v, ProgPairV2 (k1 v) (k2 v)) :
    ProgPairV2 (.choose n u k1) (.choose n u k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_choose] at h1 h2
    obtain ⟨v1, hv1⟩ := undef_pure u hu (nextLabel n s1) (bumpState n s1)
    obtain ⟨v2, hv2⟩ := undef_pure u hu (nextLabel n s2) (bumpState n s2)
    have hnl : nextLabel n s1 = nextLabel n s2 := by
      have hr := hlow.rest; cases s1; cases s2; cases hr; rfl
    have hv : v1 = v2 := hdet D (nextLabel n s1) (bumpState n s1) (bumpState n s2) v1 v2 (lowEq_bump n hlow) hv1 (by rw [hnl]; exact hv2)
    subst hv
    rw [hv1] at h1; rw [hv2] at h2
    have hstep1 : DataMemStep s1 (bumpState n s1) := .inl (.pure_rm rfl rfl)
    have hstep2 : DataMemStep s2 (bumpState n s2) := .inl (.pure_rm rfl rfl)
    exact hk v1 D (bumpState n s1) (bumpState n s2) t1 t2
      (hent1.afterReach (.step hstep1 (.refl _))) (hent2.afterReach (.step hstep2 (.refl _)))
      (lowEq_bump n hlow) h1 h2 hpub hva

theorem pp_test_pub {c1 c2 : State → Bool}
    (hc : ∀ s1 s2, UserContentRegsEq s1.regs s2.regs → c1 s1 = c2 s2)
    {t1 t2 e1 e2 : Prog} (ht : ProgPairV2 t1 t2) (he : ProgPairV2 e1 e2) :
    ProgPairV2 (.test c1 t1 e1) (.test c2 t2 e2) :=
  fun D s1 s2 u1 u2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_test] at h1 h2
    rw [← hc s1 s2 hlow.regs] at h2
    cases hcs : c1 s1 <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte] at h1 h2
    · exact he D s1 s2 u1 u2 hent1 hent2 hlow h1 h2 hpub hva
    · exact ht D s1 s2 u1 u2 hent1 hent2 hlow h1 h2 hpub hva

theorem pp_test_false_of_entry {c1 c2 : State → Bool}
    (hc1 : ∀ s, DataMemFormEntry s → c1 s = false)
    (hc : ∀ s1 s2, UserContentRegsEq s1.regs s2.regs → c1 s1 = c2 s2)
    {t1 t2 e1 e2 : Prog} (he : ProgPairV2 e1 e2) :
    ProgPairV2 (.test c1 t1 e1) (.test c2 t2 e2) :=
  fun D s1 s2 u1 u2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_test, hc1 s1 hent1] at h1
    rw [Prog.run_test, ← hc s1 s2 hlow.regs, hc1 s1 hent1] at h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    exact he D s1 s2 u1 u2 hent1 hent2 hlow h1 h2 hpub hva

theorem pp_test_noOk_t (c1 c2 : State → Bool)
    {t1 t2 e1 e2 : Prog}
    (ht1 : ∀ s u, t1.run s ≠ .ok () u) (ht2 : ∀ s u, t2.run s ≠ .ok () u)
    (he : ProgPairV2 e1 e2) :
    ProgPairV2 (.test c1 t1 e1) (.test c2 t2 e2) :=
  fun D s1 s2 u1 u2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_test] at h1 h2
    cases hc1 : c1 s1 with
    | true => rw [hc1] at h1; simp only [↓reduceIte] at h1; exact (ht1 s1 u1 h1).elim
    | false =>
      cases hc2 : c2 s2 with
      | true => rw [hc2] at h2; simp only [↓reduceIte] at h2; exact (ht2 s2 u2 h2).elim
      | false =>
        rw [hc1] at h1; rw [hc2] at h2
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact he D s1 s2 u1 u2 hent1 hent2 hlow h1 h2 hpub hva

theorem pp_call_noOk {α : Type} (c1 c2 : State → Call α)
    (hno1 : ∀ s a u, (c1 s).run s ≠ .ok a u) (k1 k2 : α → Prog) :
    ProgPairV2 (.call c1 k1) (.call c2 k2) :=
  fun _ s1 _ _ _ _ _ _ h1 _ _ _ => by
    rw [Prog.run_call] at h1
    cases oc : (c1 s1).run s1 with
    | error _ _ => rw [oc] at h1; cases h1
    | ok v u => exact (hno1 s1 v u oc).elim

/-! ### `Mem.Call` paired combinators (deriving `va1 = va2` from `dataVATraceV2`!) -/

private theorem concat_pair_post {D : Nat → Prop} {s1 s2 u1 u2 t1 t2 : State}
    (hp1a : EventsPrefix s1 u1) (hp1b : EventsPrefix u1 t1)
    (hp2a : EventsPrefix s2 u2) (hp2b : EventsPrefix u2 t2)
    (hev1 : (eventDelta s1 u1).map eraseValue = (eventDelta s2 u2).map eraseValue)
    (hev2 : (eventDelta u1 t1).map eraseValue = (eventDelta u2 t2).map eraseValue)
    (hlow2 : LowEq (fun pa => (D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1)) ∨
        pa ∈ contentWrittenBytes (eventDelta u1 t1)) t1 t2) :
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  refine ⟨?_, ?_⟩
  · rw [eventDelta_concat hp1a hp1b, eventDelta_concat hp2a hp2b,
        List.map_append, List.map_append, hev1, hev2]
  · refine LowEq.mono (fun pa h => ?_) hlow2
    rw [eventDelta_concat hp1a hp1b, contentWrittenBytes_append]
    rcases h with (hD | hW1) | hW2
    · exact .inl hD
    · exact .inr (List.mem_append_left _ hW1)
    · exact .inr (List.mem_append_right _ hW2)

/-- Paired `Mem.Call.read` (derives `va1 = va2` from `dataVATraceV2` head, discharges via
`memRead2_pair`, and advances `DataMemFormEntry` + `LowEq` to the continuation). -/
theorem pp_call_mem_read (va1 va2 : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    {k1 k2 : BitVec (sz * 8) → Prog}
    (hr1 : ∀ v, ProgReach (k1 v)) (hr2 : ∀ v, ProgReach (k2 v))
    (hk : va1 = va2 → ∀ v1 v2, ProgPairV2 (k1 v1) (k2 v2)) :
    ProgPairV2 (.call (fun _ => .mem (.read va1 sz acc)) k1)
      (.call (fun _ => .mem (.read va2 sz acc)) k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_call] at h1 h2
    cases oc1 : (Call.mem (Mem.Call.read va1 sz acc)).run s1 with
    | error _ _ => rw [oc1] at h1; cases h1
    | ok v1 u1 =>
      cases oc2 : (Call.mem (Mem.Call.read va2 sz acc)).run s2 with
      | error _ _ => rw [oc2] at h2; cases h2
      | ok v2 u2 =>
        rw [oc1] at h1; rw [oc2] at h2; dsimp only at h1 h2
        have hmr1 : ∃ w1, Mem_read__2 va1 sz acc false false s1 = .ok w1 u1 := by
          change Mem_read va1 sz acc s1 = .ok v1 u1 at oc1; unfold Mem_read at oc1
          obtain ⟨_, sa, oa, oc1⟩ := bind_ok_elim oc1; obtain ⟨_, hsa⟩ := assert_ok_elim _ _ oa; subst sa
          simp only [Functor.map, EStateM.map] at oc1
          cases om : Mem_read__2 va1 sz acc false false s1 with
          | error _ _ => rw [om] at oc1; cases oc1
          | ok w u' => rw [om] at oc1; cases oc1; exact ⟨w, rfl⟩
        have hmr2 : ∃ w2, Mem_read__2 va2 sz acc false false s2 = .ok w2 u2 := by
          change Mem_read va2 sz acc s2 = .ok v2 u2 at oc2; unfold Mem_read at oc2
          obtain ⟨_, sa, oa, oc2⟩ := bind_ok_elim oc2; obtain ⟨_, hsa⟩ := assert_ok_elim _ _ oa; subst sa
          simp only [Functor.map, EStateM.map] at oc2
          cases om : Mem_read__2 va2 sz acc false false s2 with
          | error _ _ => rw [om] at oc2; cases oc2
          | ok w u' => rw [om] at oc2; cases oc2; exact ⟨w, rfl⟩
        obtain ⟨w1, om1⟩ := hmr1; obtain ⟨w2, om2⟩ := hmr2
        obtain ⟨hrm1, hp1a, n1, hhd1⟩ := memRead2_head_va_reaches va1 sz acc false hel hrelAcc s1 u1 w1 hent1.release om1
        obtain ⟨hrm2, hp2a, n2, hhd2⟩ := memRead2_head_va_reaches va2 sz acc false hel hrelAcc s2 u2 w2 hent2.release om2
        have hru1 : DataMemStepReach s1 u1 := .of_memSingleReach hrm1
        have hru2 : DataMemStepReach s2 u2 := .of_memSingleReach hrm2
        obtain ⟨hrk1, hp1b⟩ := hr1 v1 u1 t1 (hent1.afterReach hru1) h1
        obtain ⟨hrk2, hp2b⟩ := hr2 v2 u2 t2 (hent2.afterReach hru2) h2
        have hd1 := eventDelta_concat hp1a hp1b
        have hd2 := eventDelta_concat hp2a hp2b
        have hva_eq : va1 = va2 := by
          apply head?_va_eq hva
          · rw [hd1, dataVATraceV2_append]; exact head?_append_of_some hhd1
          · rw [hd2, dataVATraceV2_append]; exact head?_append_of_some hhd2
        subst hva_eq
        have hpub1 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 u1), ¬ D pa := fun pa hpa =>
          hpub pa (by rw [hd1, nonDataReadBytesV2_append]; exact List.mem_append_left _ hpa)
        obtain ⟨_, _, hev1, hlow1⟩ :=
          memRead2_pair va1 sz acc false false hel D s1 s2 u1 u2 w1 w2 hent1.release hlow om1 om2 hpub1
        have hva1 : dataVATraceV2 (eventDelta s1 u1) = dataVATraceV2 (eventDelta s2 u2) :=
          dataVATraceV2_eq_of_eraseValue_eq hev1
        have hva2 : dataVATraceV2 (eventDelta u1 t1) = dataVATraceV2 (eventDelta u2 t2) := by
          rw [hd1, hd2, dataVATraceV2_append, dataVATraceV2_append, hva1] at hva
          exact List.append_cancel_left hva
        have hpub2 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta u1 t1),
            ¬ (D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1)) := by
          intro pa hpa h
          rcases h with hD | hW
          · exact hpub pa (by rw [hd1, nonDataReadBytesV2_append]; exact List.mem_append_right _ hpa) hD
          · exact hent1.noDataInLaterWalk (.refl s1) hru1 hrk1 pa hW hpa
        obtain ⟨hev2, hlow2⟩ := hk rfl v1 v2 (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1))
          u1 u2 t1 t2 (hent1.afterReach hru1) (hent2.afterReach hru2) hlow1 h1 h2 hpub2 hva2
        exact concat_pair_post hp1a hp1b hp2a hp2b hev1 hev2 hlow2

/-- Paired `Mem.Call.readP` (derives `va1 = va2` from `dataVATraceV2` head). -/
theorem pp_call_mem_readP (va1 va2 : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (p : Bool)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    {k1 k2 : BitVec (sz * 8) → Prog}
    (hr1 : ∀ v, ProgReach (k1 v)) (hr2 : ∀ v, ProgReach (k2 v))
    (hk : va1 = va2 → ∀ v1 v2, ProgPairV2 (k1 v1) (k2 v2)) :
    ProgPairV2 (.call (fun _ => .mem (.readP va1 sz acc p)) k1)
      (.call (fun _ => .mem (.readP va2 sz acc p)) k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_call] at h1 h2
    cases oc1 : (Call.mem (Mem.Call.readP va1 sz acc p)).run s1 with
    | error _ _ => rw [oc1] at h1; cases h1
    | ok v1 u1 =>
      cases oc2 : (Call.mem (Mem.Call.readP va2 sz acc p)).run s2 with
      | error _ _ => rw [oc2] at h2; cases h2
      | ok v2 u2 =>
        rw [oc1] at h1; rw [oc2] at h2; dsimp only at h1 h2
        have hmr1 : ∃ w1, Mem_read__2 va1 sz acc p false s1 = .ok w1 u1 := by
          change Mem_read__1 va1 sz acc p s1 = .ok v1 u1 at oc1; unfold Mem_read__1 at oc1
          obtain ⟨_, sa, oa, oc1⟩ := bind_ok_elim oc1; obtain ⟨_, hsa⟩ := assert_ok_elim _ _ oa; subst sa
          simp only [Functor.map, EStateM.map] at oc1
          cases om : Mem_read__2 va1 sz acc p false s1 with
          | error _ _ => rw [om] at oc1; cases oc1
          | ok w u' => rw [om] at oc1; cases oc1; exact ⟨w, rfl⟩
        have hmr2 : ∃ w2, Mem_read__2 va2 sz acc p false s2 = .ok w2 u2 := by
          change Mem_read__1 va2 sz acc p s2 = .ok v2 u2 at oc2; unfold Mem_read__1 at oc2
          obtain ⟨_, sa, oa, oc2⟩ := bind_ok_elim oc2; obtain ⟨_, hsa⟩ := assert_ok_elim _ _ oa; subst sa
          simp only [Functor.map, EStateM.map] at oc2
          cases om : Mem_read__2 va2 sz acc p false s2 with
          | error _ _ => rw [om] at oc2; cases oc2
          | ok w u' => rw [om] at oc2; cases oc2; exact ⟨w, rfl⟩
        obtain ⟨w1, om1⟩ := hmr1; obtain ⟨w2, om2⟩ := hmr2
        obtain ⟨hrm1, hp1a, n1, hhd1⟩ := memRead2_head_va_reaches va1 sz acc p hel hrelAcc s1 u1 w1 hent1.release om1
        obtain ⟨hrm2, hp2a, n2, hhd2⟩ := memRead2_head_va_reaches va2 sz acc p hel hrelAcc s2 u2 w2 hent2.release om2
        have hru1 : DataMemStepReach s1 u1 := .of_memSingleReach hrm1
        have hru2 : DataMemStepReach s2 u2 := .of_memSingleReach hrm2
        obtain ⟨hrk1, hp1b⟩ := hr1 v1 u1 t1 (hent1.afterReach hru1) h1
        obtain ⟨hrk2, hp2b⟩ := hr2 v2 u2 t2 (hent2.afterReach hru2) h2
        have hd1 := eventDelta_concat hp1a hp1b
        have hd2 := eventDelta_concat hp2a hp2b
        have hva_eq : va1 = va2 := by
          apply head?_va_eq hva
          · rw [hd1, dataVATraceV2_append]; exact head?_append_of_some hhd1
          · rw [hd2, dataVATraceV2_append]; exact head?_append_of_some hhd2
        subst hva_eq
        have hpub1 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 u1), ¬ D pa := fun pa hpa =>
          hpub pa (by rw [hd1, nonDataReadBytesV2_append]; exact List.mem_append_left _ hpa)
        obtain ⟨_, _, hev1, hlow1⟩ :=
          memRead2_pair va1 sz acc p false hel D s1 s2 u1 u2 w1 w2 hent1.release hlow om1 om2 hpub1
        have hva1 : dataVATraceV2 (eventDelta s1 u1) = dataVATraceV2 (eventDelta s2 u2) :=
          dataVATraceV2_eq_of_eraseValue_eq hev1
        have hva2 : dataVATraceV2 (eventDelta u1 t1) = dataVATraceV2 (eventDelta u2 t2) := by
          rw [hd1, hd2, dataVATraceV2_append, dataVATraceV2_append, hva1] at hva
          exact List.append_cancel_left hva
        have hpub2 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta u1 t1),
            ¬ (D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1)) := by
          intro pa hpa h
          rcases h with hD | hW
          · exact hpub pa (by rw [hd1, nonDataReadBytesV2_append]; exact List.mem_append_right _ hpa) hD
          · exact hent1.noDataInLaterWalk (.refl s1) hru1 hrk1 pa hW hpa
        obtain ⟨hev2, hlow2⟩ := hk rfl v1 v2 (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1))
          u1 u2 t1 t2 (hent1.afterReach hru1) (hent2.afterReach hru2) hlow1 h1 h2 hpub2 hva2
        exact concat_pair_post hp1a hp1b hp2a hp2b hev1 hev2 hlow2

/-- Paired `Mem.Call.write` (derives `va1 = va2` from `dataVATraceV2` head). -/
theorem pp_call_mem_write (va1 va2 : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (w1 w2 : BitVec (sz * 8)) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    {k1 k2 : Unit → Prog}
    (hr1 : ∀ v, ProgReach (k1 v)) (hr2 : ∀ v, ProgReach (k2 v))
    (hk : va1 = va2 → ProgPairV2 (k1 ()) (k2 ())) :
    ProgPairV2 (.call (fun _ => .mem (.write va1 sz acc w1)) k1)
      (.call (fun _ => .mem (.write va2 sz acc w2)) k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_call] at h1 h2
    cases oc1 : (Call.mem (Mem.Call.write va1 sz acc w1)).run s1 with
    | error _ _ => rw [oc1] at h1; cases h1
    | ok v1 u1 =>
      cases oc2 : (Call.mem (Mem.Call.write va2 sz acc w2)).run s2 with
      | error _ _ => rw [oc2] at h2; cases h2
      | ok v2 u2 =>
        rw [oc1] at h1; rw [oc2] at h2; dsimp only at h1 h2
        change Mem_set__2 va1 sz acc false false (Sail.BitVec.castWidth w1) s1 = .ok () u1 at oc1
        change Mem_set__2 va2 sz acc false false (Sail.BitVec.castWidth w2) s2 = .ok () u2 at oc2
        obtain ⟨hrm1, hp1a, n1, hhd1⟩ := memSet2_head_va_reaches va1 sz acc false (Sail.BitVec.castWidth w1) hel hrelAcc s1 u1 hent1.release oc1
        obtain ⟨hrm2, hp2a, n2, hhd2⟩ := memSet2_head_va_reaches va2 sz acc false (Sail.BitVec.castWidth w2) hel hrelAcc s2 u2 hent2.release oc2
        have hru1 : DataMemStepReach s1 u1 := .of_memSingleReach hrm1
        have hru2 : DataMemStepReach s2 u2 := .of_memSingleReach hrm2
        obtain ⟨hrk1, hp1b⟩ := hr1 () u1 t1 (hent1.afterReach hru1) h1
        obtain ⟨hrk2, hp2b⟩ := hr2 () u2 t2 (hent2.afterReach hru2) h2
        have hd1 := eventDelta_concat hp1a hp1b
        have hd2 := eventDelta_concat hp2a hp2b
        have hva_eq : va1 = va2 := by
          apply head?_va_eq hva
          · rw [hd1, dataVATraceV2_append]; exact head?_append_of_some hhd1
          · rw [hd2, dataVATraceV2_append]; exact head?_append_of_some hhd2
        subst hva_eq
        have hpub1 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 u1), ¬ D pa := fun pa hpa =>
          hpub pa (by rw [hd1, nonDataReadBytesV2_append]; exact List.mem_append_left _ hpa)
        obtain ⟨_, _, hev1, hlow1⟩ :=
          memSet2_pair va1 sz acc false false (Sail.BitVec.castWidth w1) (Sail.BitVec.castWidth w2)
            hel hrelAcc D s1 s2 u1 u2 hent1.release hlow oc1 oc2 hpub1
        have hva1 : dataVATraceV2 (eventDelta s1 u1) = dataVATraceV2 (eventDelta s2 u2) :=
          dataVATraceV2_eq_of_eraseValue_eq hev1
        have hva2 : dataVATraceV2 (eventDelta u1 t1) = dataVATraceV2 (eventDelta u2 t2) := by
          rw [hd1, hd2, dataVATraceV2_append, dataVATraceV2_append, hva1] at hva
          exact List.append_cancel_left hva
        have hpub2 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta u1 t1),
            ¬ (D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1)) := by
          intro pa hpa h
          rcases h with hD | hW
          · exact hpub pa (by rw [hd1, nonDataReadBytesV2_append]; exact List.mem_append_right _ hpa) hD
          · exact hent1.noDataInLaterWalk (.refl s1) hru1 hrk1 pa hW hpa
        obtain ⟨hev2, hlow2⟩ := hk rfl (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1))
          u1 u2 t1 t2 (hent1.afterReach hru1) (hent2.afterReach hru2) hlow1 h1 h2 hpub2 hva2
        exact concat_pair_post hp1a hp1b hp2a hp2b hev1 hev2 hlow2

/-- Paired `Mem.Call.writeP` (derives `va1 = va2` from `dataVATraceV2` head). -/
theorem pp_call_mem_writeP (va1 va2 : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (p : Bool)
    (w1 w2 : BitVec (sz * 8)) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    {k1 k2 : Unit → Prog}
    (hr1 : ∀ v, ProgReach (k1 v)) (hr2 : ∀ v, ProgReach (k2 v))
    (hk : va1 = va2 → ProgPairV2 (k1 ()) (k2 ())) :
    ProgPairV2 (.call (fun _ => .mem (.writeP va1 sz acc p w1)) k1)
      (.call (fun _ => .mem (.writeP va2 sz acc p w2)) k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_call] at h1 h2
    cases oc1 : (Call.mem (Mem.Call.writeP va1 sz acc p w1)).run s1 with
    | error _ _ => rw [oc1] at h1; cases h1
    | ok v1 u1 =>
      cases oc2 : (Call.mem (Mem.Call.writeP va2 sz acc p w2)).run s2 with
      | error _ _ => rw [oc2] at h2; cases h2
      | ok v2 u2 =>
        rw [oc1] at h1; rw [oc2] at h2; dsimp only at h1 h2
        change Mem_set__2 va1 sz acc p false (Sail.BitVec.castWidth w1) s1 = .ok () u1 at oc1
        change Mem_set__2 va2 sz acc p false (Sail.BitVec.castWidth w2) s2 = .ok () u2 at oc2
        obtain ⟨hrm1, hp1a, n1, hhd1⟩ := memSet2_head_va_reaches va1 sz acc p (Sail.BitVec.castWidth w1) hel hrelAcc s1 u1 hent1.release oc1
        obtain ⟨hrm2, hp2a, n2, hhd2⟩ := memSet2_head_va_reaches va2 sz acc p (Sail.BitVec.castWidth w2) hel hrelAcc s2 u2 hent2.release oc2
        have hru1 : DataMemStepReach s1 u1 := .of_memSingleReach hrm1
        have hru2 : DataMemStepReach s2 u2 := .of_memSingleReach hrm2
        obtain ⟨hrk1, hp1b⟩ := hr1 () u1 t1 (hent1.afterReach hru1) h1
        obtain ⟨hrk2, hp2b⟩ := hr2 () u2 t2 (hent2.afterReach hru2) h2
        have hd1 := eventDelta_concat hp1a hp1b
        have hd2 := eventDelta_concat hp2a hp2b
        have hva_eq : va1 = va2 := by
          apply head?_va_eq hva
          · rw [hd1, dataVATraceV2_append]; exact head?_append_of_some hhd1
          · rw [hd2, dataVATraceV2_append]; exact head?_append_of_some hhd2
        subst hva_eq
        have hpub1 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 u1), ¬ D pa := fun pa hpa =>
          hpub pa (by rw [hd1, nonDataReadBytesV2_append]; exact List.mem_append_left _ hpa)
        obtain ⟨_, _, hev1, hlow1⟩ :=
          memSet2_pair va1 sz acc p false (Sail.BitVec.castWidth w1) (Sail.BitVec.castWidth w2)
            hel hrelAcc D s1 s2 u1 u2 hent1.release hlow oc1 oc2 hpub1
        have hva1 : dataVATraceV2 (eventDelta s1 u1) = dataVATraceV2 (eventDelta s2 u2) :=
          dataVATraceV2_eq_of_eraseValue_eq hev1
        have hva2 : dataVATraceV2 (eventDelta u1 t1) = dataVATraceV2 (eventDelta u2 t2) := by
          rw [hd1, hd2, dataVATraceV2_append, dataVATraceV2_append, hva1] at hva
          exact List.append_cancel_left hva
        have hpub2 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta u1 t1),
            ¬ (D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1)) := by
          intro pa hpa h
          rcases h with hD | hW
          · exact hpub pa (by rw [hd1, nonDataReadBytesV2_append]; exact List.mem_append_right _ hpa) hD
          · exact hent1.noDataInLaterWalk (.refl s1) hru1 hrk1 pa hW hpa
        obtain ⟨hev2, hlow2⟩ := hk rfl (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1))
          u1 u2 t1 t2 (hent1.afterReach hru1) (hent2.afterReach hru2) hlow1 h1 h2 hpub2 hva2
        exact concat_pair_post hp1a hp1b hp2a hp2b hev1 hev2 hlow2

/-- Paired `Mem.Call.atomic` followed by a pure (zero-event, `LowEq`-preserving) continuation,
deriving `va1 = va2` from `dataVATraceV2` head. -/
theorem pp_call_mem_atomic {k : Nat} (va1 va2 : BitVec 64) (cmp1 op1 cmp2 op2 : BitVec k)
    (acc : AccessDescriptor) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    {k1 k2 : BitVec k → Prog}
    (hk_pure : ∀ v1 v2 (D' : Nat → Prop) (u1 u2 t1 t2 : State),
      LowEq D' u1 u2 →
      (k1 v1).run u1 = .ok () t1 → (k2 v2).run u2 = .ok () t2 →
      t1.events = u1.events ∧ t2.events = u2.events ∧ LowEq D' t1 t2)
    (he_k1 : ∀ v u t, (k1 v).run u = .ok () t → t.events = u.events)
    (he_k2 : ∀ v u t, (k2 v).run u = .ok () t → t.events = u.events) :
    ProgPairV2 (.call (fun _ => .mem (.atomic va1 cmp1 op1 acc)) k1)
      (.call (fun _ => .mem (.atomic va2 cmp2 op2 acc)) k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_call] at h1 h2
    cases oc1 : (Call.mem (Mem.Call.atomic va1 cmp1 op1 acc)).run s1 with
    | error _ _ => rw [oc1] at h1; cases h1
    | ok v1 u1 =>
      cases oc2 : (Call.mem (Mem.Call.atomic va2 cmp2 op2 acc)).run s2 with
      | error _ _ => rw [oc2] at h2; cases h2
      | ok v2 u2 =>
        rw [oc1] at h1; rw [oc2] at h2; dsimp only at h1 h2
        change MemAtomic va1 cmp1 op1 acc s1 = .ok v1 u1 at oc1
        change MemAtomic va2 cmp2 op2 acc s2 = .ok v2 u2 at oc2
        obtain ⟨hp1a, n1, hhd1⟩ := memAtomic_head_va va1 cmp1 op1 acc hel hrelAcc s1 u1 v1 hent1.release oc1
        obtain ⟨hp2a, n2, hhd2⟩ := memAtomic_head_va va2 cmp2 op2 acc hel hrelAcc s2 u2 v2 hent2.release oc2
        have he1_k : t1.events = u1.events := he_k1 v1 u1 t1 h1
        have he2_k : t2.events = u2.events := he_k2 v2 u2 t2 h2
        have hd1 : eventDelta s1 t1 = eventDelta s1 u1 := by simp [eventDelta, he1_k]
        have hd2 : eventDelta s2 t2 = eventDelta s2 u2 := by simp [eventDelta, he2_k]
        have hva_eq : va1 = va2 := by
          apply head?_va_eq (by rw [← hd1, ← hd2]; exact hva) hhd1 hhd2
        subst hva_eq
        rw [hd1] at hpub
        rw [hd1, hd2] at hva
        obtain ⟨_, _, hev1, hlow1⟩ :=
          memAtomic_pair va1 cmp1 op1 cmp2 op2 acc hel hrelAcc D s1 s2 u1 u2 v1 v2 hent1.release hlow oc1 oc2 hpub hva
        obtain ⟨_, _, hlow2⟩ := hk_pure v1 v2 (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1)) u1 u2 t1 t2 hlow1 h1 h2
        rw [hd1, hd2]
        exact ⟨hev1, hlow2⟩

/-- Paired `setExclusive` immediately followed by `read` at the same address (for `LDXR`/`LDAXR`):
derives `va1 = va2` from the `read`'s head VA (since `setExclusive` emits empty `dataVATraceV2`). -/
theorem pp_call_setExcl_then_read (va1 va2 : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    {k1 k2 : BitVec (sz * 8) → Prog}
    (hr1 : ∀ v, ProgReach (k1 v)) (hr2 : ∀ v, ProgReach (k2 v))
    (hk : va1 = va2 → ∀ v1 v2, ProgPairV2 (k1 v1) (k2 v2)) :
    ProgPairV2
      (.call (fun _ => .mem (.setExclusive va1 (sz : Int))) fun _ =>
        .call (fun _ => .mem (.read va1 sz acc)) k1)
      (.call (fun _ => .mem (.setExclusive va2 (sz : Int))) fun _ =>
        .call (fun _ => .mem (.read va2 sz acc)) k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_call] at h1 h2
    cases oc1 : (Call.mem (Mem.Call.setExclusive va1 (sz : Int))).run s1 with
    | error _ _ => rw [oc1] at h1; cases h1
    | ok _ u1 =>
      cases oc2 : (Call.mem (Mem.Call.setExclusive va2 (sz : Int))).run s2 with
      | error _ _ => rw [oc2] at h2; cases h2
      | ok _ u2 =>
        rw [oc1] at h1; rw [oc2] at h2; dsimp only at h1 h2
        change AArch64_SetExclusiveMonitors va1 (sz : Int) s1 = .ok () u1 at oc1
        change AArch64_SetExclusiveMonitors va2 (sz : Int) s2 = .ok () u2 at oc2
        obtain ⟨hp1a, hdv1a⟩ := setExclusive_events_clean va1 (sz : Int) s1 u1 hent1.release oc1
        obtain ⟨hp2a, hdv2a⟩ := setExclusive_events_clean va2 (sz : Int) s2 u2 hent2.release oc2
        have hru1 : DataMemStepReach s1 u1 := .step (.inr (.inr (.inr (.inl ⟨va1, (sz : Int), oc1⟩)))) (.refl _)
        have hru2 : DataMemStepReach s2 u2 := .step (.inr (.inr (.inr (.inl ⟨va2, (sz : Int), oc2⟩)))) (.refl _)
        have hread1 := h1; have hread2 := h2
        rw [Prog.run_call] at hread1 hread2
        cases or1 : (Call.mem (Mem.Call.read va1 sz acc)).run u1 with
        | error _ _ => rw [or1] at hread1; cases hread1
        | ok v1 w1 =>
          cases or2 : (Call.mem (Mem.Call.read va2 sz acc)).run u2 with
          | error _ _ => rw [or2] at hread2; cases hread2
          | ok v2 w2 =>
            rw [or1] at hread1; rw [or2] at hread2; dsimp only at hread1 hread2
            have hmr1 : ∃ x1, Mem_read__2 va1 sz acc false false u1 = .ok x1 w1 := by
              change Mem_read va1 sz acc u1 = .ok v1 w1 at or1; unfold Mem_read at or1
              obtain ⟨_, sa, oa, or1⟩ := bind_ok_elim or1; obtain ⟨_, hsa⟩ := assert_ok_elim _ _ oa; subst sa
              simp only [Functor.map, EStateM.map] at or1
              cases om : Mem_read__2 va1 sz acc false false u1 with
              | error _ _ => rw [om] at or1; cases or1
              | ok x u' => rw [om] at or1; cases or1; exact ⟨x, rfl⟩
            have hmr2 : ∃ x2, Mem_read__2 va2 sz acc false false u2 = .ok x2 w2 := by
              change Mem_read va2 sz acc u2 = .ok v2 w2 at or2; unfold Mem_read at or2
              obtain ⟨_, sa, oa, or2⟩ := bind_ok_elim or2; obtain ⟨_, hsa⟩ := assert_ok_elim _ _ oa; subst sa
              simp only [Functor.map, EStateM.map] at or2
              cases om : Mem_read__2 va2 sz acc false false u2 with
              | error _ _ => rw [om] at or2; cases or2
              | ok x u' => rw [om] at or2; cases or2; exact ⟨x, rfl⟩
            obtain ⟨x1, om1⟩ := hmr1; obtain ⟨x2, om2⟩ := hmr2
            obtain ⟨hrm1, hp1r, n1, hhd1⟩ := memRead2_head_va_reaches va1 sz acc false hel hrelAcc u1 w1 x1 (hent1.afterReach hru1).release om1
            obtain ⟨hrm2, hp2r, n2, hhd2⟩ := memRead2_head_va_reaches va2 sz acc false hel hrelAcc u2 w2 x2 (hent2.afterReach hru2).release om2
            obtain ⟨hrk1, hp1k⟩ := hr1 v1 w1 t1 ((hent1.afterReach hru1).afterReach (.of_memSingleReach hrm1)) hread1
            obtain ⟨hrk2, hp2k⟩ := hr2 v2 w2 t2 ((hent2.afterReach hru2).afterReach (.of_memSingleReach hrm2)) hread2
            have hp1b : EventsPrefix u1 t1 := hp1r.trans hp1k
            have hp2b : EventsPrefix u2 t2 := hp2r.trans hp2k
            have hd1 := eventDelta_concat hp1a hp1b
            have hd2 := eventDelta_concat hp2a hp2b
            have hva_eq : va1 = va2 := by
              apply head?_va_eq hva
              · rw [hd1, dataVATraceV2_append, hdv1a, List.nil_append, eventDelta_concat hp1r hp1k, dataVATraceV2_append]
                exact head?_append_of_some hhd1
              · rw [hd2, dataVATraceV2_append, hdv2a, List.nil_append, eventDelta_concat hp2r hp2k, dataVATraceV2_append]
                exact head?_append_of_some hhd2
            subst hva_eq
            have hpub1 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 u1), ¬ D pa := fun pa hpa =>
              hpub pa (by rw [hd1, nonDataReadBytesV2_append]; exact List.mem_append_left _ hpa)
            obtain ⟨_, _, hev1, hlow1⟩ := setExclusive_pair va1 (sz : Int) D s1 s2 u1 u2 hent1.release hlow oc1 oc2 hpub1
            have hva2 : dataVATraceV2 (eventDelta u1 t1) = dataVATraceV2 (eventDelta u2 t2) := by
              rw [hd1, hd2, dataVATraceV2_append, dataVATraceV2_append, hdv1a, hdv2a, List.nil_append, List.nil_append] at hva
              exact hva
            have hpub2 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta u1 t1),
                ¬ (D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1)) := by
              intro pa hpa h
              rcases h with hD | hW
              · exact hpub pa (by rw [hd1, nonDataReadBytesV2_append]; exact List.mem_append_right _ hpa) hD
              · exact hent1.noDataInLaterWalk (.refl s1) hru1 ((DataMemStepReach.of_memSingleReach hrm1).trans hrk1) pa hW hpa
            obtain ⟨hev2, hlow2⟩ :=
              (pp_call_mem_read va1 va1 sz acc hel hrelAcc hr1 hr2 hk)
                (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1))
                u1 u2 t1 t2 (hent1.afterReach hru1) (hent2.afterReach hru2) hlow1 h1 h2 hpub2 hva2
            exact concat_pair_post hp1a hp1b hp2a hp2b hev1 hev2 hlow2

/-- Paired `exclusivePass` given equal attempt VA `va` (derived from `exclStoreObservedTrace`
for `STXR`/`STLXR`): proves equal boolean return `pass1 = pass2`, equal erased walk events,
and passes the same `pass` to the continuation. -/
theorem pp_call_exclPass (va : BitVec 64) (sz : Int)
    {k1 k2 : Bool → Prog}
    (hr1 : ∀ b, ProgReach (k1 b)) (hr2 : ∀ b, ProgReach (k2 b))
    (hk : ∀ pass, ProgPairV2 (k1 pass) (k2 pass)) :
    ProgPairV2 (.call (fun _ => .mem (.exclusivePass va sz)) k1)
      (.call (fun _ => .mem (.exclusivePass va sz)) k2) :=
  fun D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_call] at h1 h2
    cases oc1 : (Call.mem (Mem.Call.exclusivePass va sz)).run s1 with
    | error _ _ => rw [oc1] at h1; cases h1
    | ok p1 u1 =>
      cases oc2 : (Call.mem (Mem.Call.exclusivePass va sz)).run s2 with
      | error _ _ => rw [oc2] at h2; cases h2
      | ok p2 u2 =>
        rw [oc1] at h1; rw [oc2] at h2; dsimp only at h1 h2
        change AArch64_ExclusiveMonitorsPass va sz s1 = .ok p1 u1 at oc1
        change AArch64_ExclusiveMonitorsPass va sz s2 = .ok p2 u2 at oc2
        obtain ⟨hp1a, hdv1a⟩ := exclusivePass_events_clean va sz s1 u1 p1 hent1.release oc1
        obtain ⟨hp2a, hdv2a⟩ := exclusivePass_events_clean va sz s2 u2 p2 hent2.release oc2
        have hru1 : DataMemStepReach s1 u1 := .step (.inr (.inr (.inr (.inr ⟨va, sz, p1, oc1⟩)))) (.refl _)
        have hru2 : DataMemStepReach s2 u2 := .step (.inr (.inr (.inr (.inr ⟨va, sz, p2, oc2⟩)))) (.refl _)
        obtain ⟨hrk1, hp1b⟩ := hr1 p1 u1 t1 (hent1.afterReach hru1) h1
        obtain ⟨hrk2, hp2b⟩ := hr2 p2 u2 t2 (hent2.afterReach hru2) h2
        have hd1 := eventDelta_concat hp1a hp1b
        have hd2 := eventDelta_concat hp2a hp2b
        have hpub1 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 u1), ¬ D pa := fun pa hpa =>
          hpub pa (by rw [hd1, nonDataReadBytesV2_append]; exact List.mem_append_left _ hpa)
        obtain ⟨hp_eq, _, _, hev1, hlow1⟩ :=
          exclusivePass_pair va sz D s1 s2 u1 u2 p1 p2 hent1.release hlow oc1 oc2 hpub1
        subst hp_eq
        have hva2 : dataVATraceV2 (eventDelta u1 t1) = dataVATraceV2 (eventDelta u2 t2) := by
          rw [hd1, hd2, dataVATraceV2_append, dataVATraceV2_append, hdv1a, hdv2a, List.nil_append, List.nil_append] at hva
          exact hva
        have hpub2 : ∀ pa ∈ nonDataReadBytesV2 (eventDelta u1 t1),
            ¬ (D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1)) := by
          intro pa hpa h
          rcases h with hD | hW
          · exact hpub pa (by rw [hd1, nonDataReadBytesV2_append]; exact List.mem_append_right _ hpa) hD
          · exact hent1.noDataInLaterWalk (.refl s1) hru1 hrk1 pa hW hpa
        obtain ⟨hev2, hlow2⟩ := hk p1 (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 u1))
          u1 u2 t1 t2 (hent1.afterReach hru1) (hent2.afterReach hru2) hlow1 h1 h2 hpub2 hva2
        exact concat_pair_post hp1a hp1b hp2a hp2b hev1 hev2 hlow2

/-! ## 3. `BtiStep` and `EodCases` form-level lifters -/

theorem pp_bumps (ks : List Nat) {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (BtiStep.bumps ks k1) (BtiStep.bumps ks k2) := by
  induction ks with
  | nil => exact hk
  | cons n ns ih => exact pp_bump n ih

theorem pp_decodePrefix (see : Int) (ks : List Nat) {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (BtiStep.decodePrefix see ks k1) (BtiStep.decodePrefix see ks k2) := by
  unfold BtiStep.decodePrefix
  exact pp_setRegs_see see (pp_bumps ks hk)

/-- Lifts `ProgPairV2 (E.prog x) (E.prog x)` to `FormStepSoundOnV2` for any `BtiStep.spec` form. -/
theorem btiStep_formStepSoundOnV2 {form : Form} (W : FormWitness form)
    (E : BtiStep.ExecSpec W.spec.Fields) (ks : List Nat)
    (hcases : W.spec.cases = BtiStep.cases E form.seeIndex ks)
    (hprog : ∀ x : W.spec.Fields, ProgPairV2 (E.prog x) (E.prog x)) :
    FormStepSoundOnV2 (classifyForm W) W (fun _ s1 s2 => DataMemFormEntry s1 ∧ DataMemFormEntry s2) := by
  refine ⟨rfl, ?_⟩
  intro c hc real _ x D s1 s2 t1 t2 _ _ ⟨hent1, hent2⟩ hlow h1 h2 hpub hva _ _
  rw [hcases, BtiStep.cases] at hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact pp_decodePrefix form.seeIndex ks (hprog x) D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva
  rcases List.mem_cons.1 hc with rfl | hc
  · refine pp_decodePrefix form.seeIndex ks
      (pp_test_noOk_t _ _ (fun s u h => ?_) (fun s u h => ?_) (hprog x))
      D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva
    · rw [Prog.run_call] at h
      split at h
      · rename_i v w oc; dsimp only [Call.run, Exc.run] at oc; exact branchTargetException_noOk _ s v w oc
      · cases h
    · rw [Prog.run_call] at h
      split at h
      · rename_i v w oc; dsimp only [Call.run, Exc.run] at oc; exact branchTargetException_noOk _ s v w oc
      · cases h
  cases hc

/-- Lifts `∀ b x, ProgPairV2 (D b x) (D b x)` to `FormStepSoundOnV2` for any `EodCases.spec` form. -/
theorem eodCases_formStepSoundOnV2 {form : Form} (W : FormWitness form)
    (D : Bool → W.spec.Fields → Prog) (ks : List Nat)
    (hcases : W.spec.cases = EodCases.cases D form.seeIndex ks)
    (hprog : ∀ b (x : W.spec.Fields), ProgPairV2 (D b x) (D b x)) :
    FormStepSoundOnV2 (classifyForm W) W (fun _ s1 s2 => DataMemFormEntry s1 ∧ DataMemFormEntry s2) := by
  refine ⟨rfl, ?_⟩
  intro c hc real _ x D' s1 s2 t1 t2 _ _ ⟨hent1, hent2⟩ hlow h1 h2 hpub hva _ _
  rw [hcases, EodCases.cases] at hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact pp_decodePrefix form.seeIndex ks (hprog false x) D' s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva
  rcases List.mem_cons.1 hc with rfl | hc
  · exact pp_decodePrefix form.seeIndex ks (hprog true x) D' s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva
  cases hc


end IsaWitness.Std.Leak
end
