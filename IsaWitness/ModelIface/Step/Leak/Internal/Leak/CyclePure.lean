/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSkeleton

import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure`: Closing the 130 `pureEntryGuardOnly` forms
    for `proof.cycle`

For every admitted EL0 form classified `.pureNoEvents` or `.pureEntryGuardOnly` (130/235 forms:
all pure integer ALU, pure SIMD/FP, and `bti`):
* `prog_entryGuardOnly_mem`: `t.mem = s.mem` unconditionally on every `.ok () t` execution.
* `prog_entryGuardOnly_eventsPrefix`: `EventsPrefix s t` (with empty delta `[]`).
* `pureOrEntryGuard_cycleLeak_and_mem`: closes BOTH `cycleLeak s1 t1 = cycleLeak s2 t2`,
  `eventDelta s1 t1 = []`, `contentWrittenBytes (eventDelta s1 t1) = []`, AND memory low-equivalence
  `∀ pa, ¬ (D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) → t1.mem.get? pa = t2.mem.get? pa`
  across ALL 130/235 forms with ZERO extra hypotheses.
* `pureOrEntryGuard_formStepSound`: lifts to full `FormStepSound` given `PurePublicStatePreserved`
  (`UserContentRegsEq` + non-reg/mem/events `rest` preservation).
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

/-! ## 1. Memory invariance for `pureEntryGuardOnly` programs -/

private theorem occLabel_mem (k : Nat) (s : State) :
    ∃ l s', (PreSail.occLabel k : SailM ChoiceLabel) s = .ok l s' ∧ s'.mem = s.mem := by
  refine ⟨_, _, rfl, ?_⟩
  rfl

private theorem undef_pure_mem {α : Type} (u : Undef α) (hu : u.Safe) (l : ChoiceLabel) (s : State)
    :
    ∃ v, u.run l s = .ok v s :=
  undef_pure u hu l s

/-- `skipSites` never modifies memory `s.mem`. -/
theorem skipSites_mem (ks : List Nat) (s t : State)
    (h : skipSites ks s = .ok () t) : t.mem = s.mem := by
  induction ks generalizing s with
  | nil =>
    simp only [skipSites, pure, EStateM.pure] at h
    cases h; rfl
  | cons k ks ih =>
    obtain ⟨l, s', hocc, hmem⟩ := occLabel_mem k s
    simp only [skipSites, bind, EStateM.bind, hocc] at h
    exact (ih s' h).trans hmem

private theorem occLabel_events_local (site : Nat) (s : State) :
    ∃ l s', (PreSail.occLabel site : SailM ChoiceLabel) s = .ok l s' ∧ s'.events = s.events :=
  ⟨_, _, rfl, rfl⟩

private theorem skipSites_events_local (ks : List Nat) (s t : State)
    (h : skipSites ks s = .ok () t) : t.events = s.events := by
  induction ks generalizing s with
  | nil =>
    simp only [skipSites, pure, EStateM.pure] at h
    cases h; rfl
  | cons k ks ih =>
    obtain ⟨l, s', hocc, hev⟩ := occLabel_events_local k s
    simp only [skipSites, bind, EStateM.bind, hocc] at h
    exact (ih s' h).trans hev

/-- Any `Prog` whose `Calls` are all entry-guard calls (`branchTargetException`, `fpAccessTrap`,
`takeException`) never modifies memory `s.mem` on any reached-safe `.ok () t` execution. -/
theorem prog_entryGuardOnly_mem (p : Prog) (cs : List CallKind)
    (hcalls : p.Calls cs) (hguard : cs.all isEntryGuardCall = true)
    {reach : State → Prop} (hsafe : ProgSafeOn reach p) (s t : State) (hr : reach s)
    (hrun : p.run s = .ok () t) : t.mem = s.mem := by
  induction p generalizing s reach with
  | done =>
    simp only [Prog.run, pure, EStateM.pure] at hrun
    cases hrun; rfl
  | setRegs g fp frames k ih =>
    cases hcalls with
    | setRegs hk =>
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        set, MonadStateOf.set, EStateM.set] at hrun
      exact ih hk hsafe { s with regs := g s s.regs } ⟨s, hr, rfl⟩ hrun
  | bump site k ih =>
    cases hcalls with
    | bump hk =>
      obtain ⟨l, s', hocc, hmem⟩ := occLabel_mem site s
      simp only [Prog.run, bind, EStateM.bind, hocc] at hrun
      exact (ih hk hsafe s' ⟨s, l, hr, hocc⟩ hrun).trans hmem
  | skip ks k ih =>
    cases hcalls with
    | skip hk =>
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
      cases o : skipSites (ks s.regs) s with
      | error e u => rw [o] at hrun; cases hrun
      | ok a u =>
        rw [o] at hrun
        exact (ih hk hsafe u ⟨s, hr, o⟩ hrun).trans (skipSites_mem (ks s.regs) s u o)
  | peek f k ih =>
    cases hcalls with
    | peek hk =>
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
      exact ih (f s.regs) (hk (f s.regs)) (hsafe (f s.regs)) s ⟨hr, rfl⟩ hrun
  | choose site u k ih =>
    cases hcalls with
    | choose hk =>
      obtain ⟨l, s', hocc, hmem⟩ := occLabel_mem site s
      have hu : u.Safe := hsafe.1 ⟨s, hr⟩
      obtain ⟨v, hv⟩ := undef_pure_mem u hu l s'
      simp only [Prog.run, bind, EStateM.bind, hocc] at hrun; rw [hv] at hrun
      exact (ih v (hk v) (hsafe.2 v) s' ⟨s, l, s', hr, hocc, hv⟩ hrun).trans hmem
  | test c t' e' iht ihe =>
    cases hcalls with
    | test hct hce =>
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
      cases hc : c s
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrun
        exact ihe hce hsafe.2 s ⟨hr, hc⟩ hrun
      · simp only [hc, ↓reduceIte] at hrun
        exact iht hct hsafe.1 s ⟨hr, hc⟩ hrun
  | call c k _ =>
    cases hcalls with
    | call hmem _ =>
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
      cases o : (c s).run s with
      | error e u => rw [o] at hrun; cases hrun
      | ok a u =>
        have hgc : isEntryGuardCall (c s).kind = true :=
          List.all_eq_true.mp hguard (c s).kind (hmem s)
        exact False.elim (entryGuardCall_noOk (c s) hgc s a u o)
  | raise e =>
    simp only [Prog.run] at hrun
    cases hrun

/-- Any `Prog` whose `Calls` are all entry-guard calls never modifies `s.events` on any
reached-safe `.ok () t` execution. -/
theorem prog_entryGuardOnly_events_safeOn (p : Prog) (cs : List CallKind)
    (hcalls : p.Calls cs) (hguard : cs.all isEntryGuardCall = true)
    {reach : State → Prop} (hsafe : ProgSafeOn reach p) (s t : State) (hr : reach s)
    (hrun : p.run s = .ok () t) : t.events = s.events := by
  induction p generalizing s reach with
  | done =>
    simp only [Prog.run, pure, EStateM.pure] at hrun
    cases hrun; rfl
  | setRegs g fp frames k ih =>
    cases hcalls with
    | setRegs hk =>
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        set, MonadStateOf.set, EStateM.set] at hrun
      exact ih hk hsafe { s with regs := g s s.regs } ⟨s, hr, rfl⟩ hrun
  | bump site k ih =>
    cases hcalls with
    | bump hk =>
      obtain ⟨l, s', hocc, hev⟩ := occLabel_events_local site s
      simp only [Prog.run, bind, EStateM.bind, hocc] at hrun
      exact (ih hk hsafe s' ⟨s, l, hr, hocc⟩ hrun).trans hev
  | skip ks k ih =>
    cases hcalls with
    | skip hk =>
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
      cases o : skipSites (ks s.regs) s with
      | error e u => rw [o] at hrun; cases hrun
      | ok a u =>
        rw [o] at hrun
        exact (ih hk hsafe u ⟨s, hr, o⟩ hrun).trans (skipSites_events_local (ks s.regs) s u o)
  | peek f k ih =>
    cases hcalls with
    | peek hk =>
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
      exact ih (f s.regs) (hk (f s.regs)) (hsafe (f s.regs)) s ⟨hr, rfl⟩ hrun
  | choose site u k ih =>
    cases hcalls with
    | choose hk =>
      obtain ⟨l, s', hocc, hev⟩ := occLabel_events_local site s
      have hu : u.Safe := hsafe.1 ⟨s, hr⟩
      obtain ⟨v, hv⟩ := undef_pure_mem u hu l s'
      simp only [Prog.run, bind, EStateM.bind, hocc] at hrun; rw [hv] at hrun
      exact (ih v (hk v) (hsafe.2 v) s' ⟨s, l, s', hr, hocc, hv⟩ hrun).trans hev
  | test c t' e' iht ihe =>
    cases hcalls with
    | test hct hce =>
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
      cases hc : c s
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrun
        exact ihe hce hsafe.2 s ⟨hr, hc⟩ hrun
      · simp only [hc, ↓reduceIte] at hrun
        exact iht hct hsafe.1 s ⟨hr, hc⟩ hrun
  | call c k _ =>
    cases hcalls with
    | call hmem _ =>
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
      cases o : (c s).run s with
      | error e u => rw [o] at hrun; cases hrun
      | ok a u =>
        have hgc : isEntryGuardCall (c s).kind = true :=
          List.all_eq_true.mp hguard (c s).kind (hmem s)
        exact False.elim (entryGuardCall_noOk (c s) hgc s a u o)
  | raise e =>
    simp only [Prog.run] at hrun
    cases hrun

/-- Every `.pureNoEvents` or `.pureEntryGuardOnly` form leaves `s.mem` completely untouched
on any reached-safe `.ok () t` decode-execute step (covers all 130/235 forms). -/
theorem pureOrEntryGuard_mem_eq {form : Form} (W : FormWitness form)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (c : Case W.spec.Fields) (hc : c ∈ W.spec.cases) (real : Type) [SailReal real]
    (x : W.spec.Fields) {reach : State → Prop} (hsafe : ProgSafeOn reach (c.prog real x))
    (s t : State) (hr : reach s)
    (hrun : (c.prog real x).run s = .ok () t) :
    t.mem = s.mem := by
  have hguard := pureOrEntryGuard_calls W hpure
  have hpc := W.effects.calls_ok c hc real x
  exact prog_entryGuardOnly_mem (c.prog real x) W.effects.calls hpc hguard hsafe s t hr hrun

/-- Every `.pureNoEvents` or `.pureEntryGuardOnly` form satisfies `EventsPrefix s t`
(with unchanged `events`). -/
theorem pureOrEntryGuard_eventsPrefix {form : Form} (W : FormWitness form)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (c : Case W.spec.Fields) (hc : c ∈ W.spec.cases) (real : Type) [SailReal real]
    (x : W.spec.Fields) {reach : State → Prop} (hsafe : ProgSafeOn reach (c.prog real x))
    (s t : State) (hr : reach s)
    (hrun : (c.prog real x).run s = .ok () t) :
    EventsPrefix s t := by
  have hguard := pureOrEntryGuard_calls W hpure
  have hpc := W.effects.calls_ok c hc real x
  have hev := prog_entryGuardOnly_events_safeOn (c.prog real x) W.effects.calls hpc hguard hsafe s t
      hr hrun
  exact EventsPrefix.of_eq hev

/-! ## 2. Unconditional `cycleLeak` + memory `LowEq` closure for all 130 forms -/

/-- Unconditional paired-cycle closure of `cycleLeak`, erased `eventDelta`, and memory `LowEq`
for ALL 130 `.pureNoEvents` / `.pureEntryGuardOnly` forms (reached-safe). -/
theorem pureOrEntryGuard_cycleLeak_and_mem {form : Form} (W : FormWitness form)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (c : Case W.spec.Fields) (hc : c ∈ W.spec.cases) (real : Type) [SailReal real]
    (x : W.spec.Fields)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (hsafe1 : ProgSafeOn (fun s => s = s1) (c.prog real x))
    (hsafe2 : ProgSafeOn (fun s => s = s2) (c.prog real x))
    (hlow : LowEq D s1 s2)
    (hrun1 : (c.prog real x).run s1 = .ok () t1)
    (hrun2 : (c.prog real x).run s2 = .ok () t2) :
    cycleLeak s1 t1 = cycleLeak s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      contentWrittenBytes (eventDelta s1 t1) = [] ∧
      (∀ pa, ¬ (D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) →
        t1.mem.get? pa = t2.mem.get? pa) := by
  have hguard := pureOrEntryGuard_calls W hpure
  have hpc := W.effects.calls_ok c hc real x
  have hev1 := prog_entryGuardOnly_events_safeOn (c.prog real x) W.effects.calls hpc hguard hsafe1
      s1 t1 rfl hrun1
  have hev2 := prog_entryGuardOnly_events_safeOn (c.prog real x) W.effects.calls hpc hguard hsafe2
      s2 t2 rfl hrun2
  have he1 : eventDelta s1 t1 = [] := by simp [eventDelta, hev1]
  have he2 : eventDelta s2 t2 = [] := by simp [eventDelta, hev2]
  have hm1 := pureOrEntryGuard_mem_eq W hpure c hc real x hsafe1 s1 t1 rfl hrun1
  have hm2 := pureOrEntryGuard_mem_eq W hpure c hc real x hsafe2 s2 t2 rfl hrun2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cycleLeak, he1, he2, hlow.pc]
  · simp only [he1, he2]
  · simp only [he1, contentWrittenBytes, List.flatMap_nil]
  · intro pa hnd
    rw [hm1, hm2]
    exact hlow.mem pa (fun hd => hnd (.inl hd))

/-! ## 3. Full `FormStepSound` for all 130 `pureEntryGuardOnly` forms -/

/-- Remaining public-state preservation obligation (non-user-content registers and oracle/rest
fields) for a `pureEntryGuardOnly` program. -/
def PurePublicStatePreserved (p : Prog) : Prop :=
  ∀ (s1 s2 t1 t2 : State),
    UserContentRegsEq s1.regs s2.regs →
    { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2 →
    p.run s1 = .ok () t1 →
    p.run s2 = .ok () t2 →
    UserContentRegsEq t1.regs t2.regs ∧
      { t1 with regs := t2.regs, mem := t2.mem, events := t2.events } = t2

/-- Full `FormStepSound` for every `.pureNoEvents` or `.pureEntryGuardOnly` form (130/235 forms),
reducing `ActionLeakPreserved` cleanly to `PurePublicStatePreserved`. -/
theorem PurePublicStatePreserved.intro {p : Prog}
    (h : ∀ (s1 s2 t1 t2 : State),
      UserContentRegsEq s1.regs s2.regs →
      { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2 →
      p.run s1 = .ok () t1 →
      p.run s2 = .ok () t2 →
      UserContentRegsEq t1.regs t2.regs ∧
        { t1 with regs := t2.regs, mem := t2.mem, events := t2.events } = t2) :
    PurePublicStatePreserved p :=
  h

theorem pureOrEntryGuard_formStepSound {form : Form} (W : FormWitness form)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (hpub : ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
      ∀ (s1 s2 t1 t2 : State),
        ProgSafeOn (fun s => s = s1) (c.prog real x) →
        ProgSafeOn (fun s => s = s2) (c.prog real x) →
        UserContentRegsEq s1.regs s2.regs →
        { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2 →
        (c.prog real x).run s1 = .ok () t1 →
        (c.prog real x).run s2 = .ok () t2 →
        UserContentRegsEq t1.regs t2.regs ∧
          { t1 with regs := t2.regs, mem := t2.mem, events := t2.events } = t2) :
    FormStepSound (classifyForm W) W := by
  refine FormStepSound.intro rfl ?_
  intro c hc real _ x D s1 s2 t1 t2 hsafe1 hsafe2 hlow hrun1 hrun2 _ _ _ _
  obtain ⟨_, hev, _, hmem⟩ :=
    pureOrEntryGuard_cycleLeak_and_mem W hpure c hc real x D s1 s2 t1 t2 hsafe1 hsafe2 hlow hrun1
        hrun2
  obtain ⟨hregs, hrest⟩ :=
    hpub c hc real x s1 s2 t1 t2 hsafe1 hsafe2 hlow.regs hlow.rest hrun1 hrun2
  exact ⟨hev, ⟨hregs, hmem, hrest⟩⟩




/-! ## 4. `UserContentRegsEq` algebra & automatic `Footprint.Frames` preservation -/

private theorem withUserBits_self (x : BitVec 64) : withUserBits x x = x := by
  unfold withUserBits
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases x[i] <;> cases userPstateMask[i] <;> rfl

private theorem withUserBits_left (a b c : BitVec 64) :
    withUserBits (withUserBits a b) c = withUserBits a c := by
  unfold withUserBits
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> cases userPstateMask[i] <;> rfl

/-- `userContentOf r r = r`. -/
theorem userContentOf_self (r : Regs) : userContentOf r r = r := by
  unfold userContentOf
  cases r
  simp only [Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2,
    Regs.ref_BitVec_64, withUserBits_self]
  congr 1
  funext k
  by_cases h1 : k = .SPSR_EL2
  · subst h1; simp [RegMap.set]
  · by_cases h2 : k = .SPSR_EL1
    · subst h2; simp [RegMap.set]
    · by_cases h3 : k = .TPIDR2_EL0
      · subst h3; simp [RegMap.set]
      · by_cases h4 : k = .TPIDR_EL0
        · subst h4; simp [RegMap.set]
        · simp [RegMap.set, h1, h2, h3, h4]

/-- Overwriting user content twice from the left ignores the middle register file. -/
theorem userContentOf_left (r1 r2 r3 : Regs) :
    userContentOf (userContentOf r1 r2) r3 = userContentOf r1 r3 := by
  unfold userContentOf
  cases r1; cases r2; cases r3
  simp only [Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2,
    Regs.ref_BitVec_64]
  congr 1
  funext k
  by_cases h1 : k = .SPSR_EL2
  · subst h1; simp [RegMap.set, withUserBits_left]
  · by_cases h2 : k = .SPSR_EL1
    · subst h2; simp [RegMap.set, withUserBits_left]
    · by_cases h3 : k = .TPIDR2_EL0
      · subst h3; simp [RegMap.set]
      · by_cases h4 : k = .TPIDR_EL0
        · subst h4; simp [RegMap.set]
        · simp [RegMap.set, h1, h2, h3, h4]

theorem UserContentRegsEq.refl (r : Regs) : UserContentRegsEq r r :=
  (userContentOf_self r).symm

theorem UserContentRegsEq.symm {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    UserContentRegsEq r2 r1 := by
  unfold UserContentRegsEq at h ⊢
  rw [h, userContentOf_left, userContentOf_self]

theorem UserContentRegsEq.trans {r1 r2 r3 : Regs}
    (h12 : UserContentRegsEq r1 r2) (h23 : UserContentRegsEq r2 r3) :
    UserContentRegsEq r1 r3 := by
  unfold UserContentRegsEq at h12 h23 ⊢
  calc
    r3 = userContentOf r2 r3 := h23
    _ = userContentOf (userContentOf r1 r2) r3 := congrArg (fun x => userContentOf x r3) h12
    _ = userContentOf r1 r3 := userContentOf_left r1 r2 r3

/-- Local check matching `isUserContentLoc` for `Footprint.Frames` preservation proofs. -/
def isUserContentFootprintLoc : Loc → Bool
  | .gpr _ | .nzcv | .pstate .DIT | .pstate .TCO | .pstate .SSBS
  | .z _ | .vlow _ | .p _
  | .field .SP_EL0 | .field .«_ZT0» | .field .«_ZA» | .field .«_FFR»
  | .field .FPSR | .field .FPCR
  | .bBitVec_64 .TPIDR_EL0 | .bBitVec_64 .TPIDR2_EL0 => true
  | _ => false

/-- Copying any EL0 user-content location into the left argument of `userContentOf` is invisible. -/
theorem userContentOf_loc_copy_left (l : Loc) (hl : isUserContentFootprintLoc l = true)
    (src dst r : Regs) :
    userContentOf (l.copy src dst) r = userContentOf dst r := by
  cases l with
  | gpr i => rfl
  | nzcv => rfl
  | pstate f =>
    cases f <;> first | rfl | simp [isUserContentFootprintLoc] at hl
  | z i => rfl
  | vlow i => rfl
  | p i => rfl
  | field f =>
    cases f <;> first | rfl | simp [isUserContentFootprintLoc] at hl
  | bBitVec_64 k =>
    cases k <;> try (simp [isUserContentFootprintLoc] at hl)
    · unfold userContentOf Loc.copy
      simp only [Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2,
        Regs.ref_BitVec_64]
      congr 1
      funext j
      by_cases hj : j = .TPIDR_EL0
      · subst hj; simp [RegMap.set]
      · simp [RegMap.set, hj]
    · unfold userContentOf Loc.copy
      simp only [Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2,
        Regs.ref_BitVec_64]
      congr 1
      funext j
      by_cases hj : j = .TPIDR2_EL0
      · subst hj; simp [RegMap.set]
      · simp [RegMap.set, hj]
  | bBitVec_32 _ | bVector_BitVec_32_16 _ | bVector_BitVec_32_4 _ | bVector_BitVec_64_32 _
  | bVector_BitVec_64_16 _ | bVector_BitVec_64_4 _ | bVector_BitVec_32_31 _ | bBool _
  | bInt _ | bBitVec_1 _ | bBitVec_56 _ | bBitVec_16 _ | bBitVec_4 _ | bBitVec_128 _
  | bVector_Bool_32 _ | bVector_BitVec_64_64 _ | bOption_InterruptID _ | bBitVec_8 _
  | bBitVec_2 _ | bVector_BitVec_64_7 _ | bSignal _ =>
    simp [isUserContentFootprintLoc] at hl

/-- Restoring a footprint of EL0 user-content locations in the left argument of `userContentOf`
is invisible. -/
theorem userContentOf_restore_left (fp : Footprint)
    (hfp : ∀ l ∈ fp, isUserContentFootprintLoc l = true) (src dst r : Regs) :
    userContentOf (fp.restore src dst) r = userContentOf dst r := by
  induction fp generalizing dst with
  | nil => rfl
  | cons l ls ih =>
    simp only [Footprint.restore, List.foldl_cons]
    exact (ih (fun x hx => hfp x (List.mem_cons_of_mem l hx)) (l.copy src dst)).trans
      (userContentOf_loc_copy_left l (hfp l (List.mem_cons_self ..)) src dst r)

/-- Any register update `g` framed by a user-content footprint preserves `UserContentRegsEq`
from input to output (`UserContentRegsEq r (g r)`). -/
theorem frames_userContent_step {fp : Footprint} {g : Regs → Regs}
    (hfr : fp.Frames g) (hfp : ∀ l ∈ fp, isUserContentFootprintLoc l = true) (r : Regs) :
    UserContentRegsEq r (g r) := by
  unfold UserContentRegsEq
  have h1 := userContentOf_restore_left fp hfp r (g r) (g r)
  rw [hfr r, userContentOf_self] at h1
  exact h1.symm

/-- Any register update `g` framed by a user-content footprint preserves `UserContentRegsEq`
across paired executions (`UserContentRegsEq r1 r2 → UserContentRegsEq (g1 r1) (g2 r2)`). -/
theorem frames_userContent_preserves {fp : Footprint} {g1 g2 : Regs → Regs}
    (hfr1 : fp.Frames g1) (hfr2 : fp.Frames g2)
    (hfp : ∀ l ∈ fp, isUserContentFootprintLoc l = true)
    {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    UserContentRegsEq (g1 r1) (g2 r2) :=
  ((frames_userContent_step hfr1 hfp r1).symm.trans h).trans (frames_userContent_step hfr2 hfp r2)


/-! ## 6. Public-register projections and `isUserContentFootprintLoc` helpers -/

theorem userContentRegsEq_bank_Bool {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    r1.bank_Bool = r2.bank_Bool := by
  have hc := congrArg Regs.bank_Bool h
  simpa [userContentOf] using hc.symm

theorem userContentRegsEq_bank_BitVec_32 {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    r1.bank_BitVec_32 = r2.bank_BitVec_32 := by
  have hc := congrArg Regs.bank_BitVec_32 h
  simpa [userContentOf] using hc.symm

theorem userContentRegsEq_BTypeCompatible {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    r1.BTypeCompatible = r2.BTypeCompatible := by
  have hc := congrArg Regs.BTypeCompatible h
  simpa [userContentOf] using hc.symm

theorem userContentRegsEq_PSTATE_BTYPE {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    r1.PSTATE.BTYPE = r2.PSTATE.BTYPE := by
  have hc := congrArg (fun r : Regs => r.PSTATE.BTYPE) h
  simpa [userContentOf] using hc.symm

theorem userContentRegsEq_MDCCSR_EL0 {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    r1.bank_BitVec_64 .MDCCSR_EL0 = r2.bank_BitVec_64 .MDCCSR_EL0 := by
  have hc := congrArg (fun r : Regs => r.bank_BitVec_64 .MDCCSR_EL0) h
  simpa [userContentOf, Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1,
    Register.SPSR_EL2, Regs.ref_BitVec_64, RegMap.set] using hc.symm

/-- Writing a constant `see` index to `Register.SEE` preserves `UserContentRegsEq`. -/
theorem userContentRegsEq_SEE_set (see : Int) {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    UserContentRegsEq (Register.SEE.set see r1) (Register.SEE.set see r2) := by
  unfold UserContentRegsEq at h ⊢
  have h1 : userContentOf (Register.SEE.set see r1) (Register.SEE.set see r2) =
      Register.SEE.set see (userContentOf r1 r2) := rfl
  rw [h1, ← h]

theorem isUserContentFootprintLoc_gpr (i : Fin 31) :
    isUserContentFootprintLoc (.gpr i) = true := by rfl

theorem isUserContentFootprintLoc_nzcv :
    isUserContentFootprintLoc .nzcv = true := by rfl

theorem isUserContentFootprintLoc_z (i : Fin 32) :
    isUserContentFootprintLoc (.z i) = true := by rfl

theorem isUserContentFootprintLoc_vlow (i : Fin 32) :
    isUserContentFootprintLoc (.vlow i) = true := by rfl

theorem isUserContentFootprintLoc_p (i : Fin 16) :
    isUserContentFootprintLoc (.p i) = true := by rfl

theorem isUserContentFootprintLoc_sp_el0 :
    isUserContentFootprintLoc (.field .SP_EL0) = true := by rfl

theorem isUserContentFootprintLoc_fpsr :
    isUserContentFootprintLoc (.field .FPSR) = true := by rfl

theorem isUserContentFootprintLoc_fpcr :
    isUserContentFootprintLoc (.field .FPCR) = true := by rfl


end IsaWitness.Std.Leak
end
