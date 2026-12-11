/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemPrim
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg

import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton

public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemProg`: `Prog` structural induction for the 85 `explicitDataMem` forms

Lifts `MemCallPairSound Release`, `ProfileCallPairSound`, `dataMemGuardCall_noOk`, and
`frames_userContent_preserves` across every `Prog` constructor (`done`, `setRegs`, `bump`, `skip`,
`peek`, `choose`, `test`, `call`, `raise`) to discharge `DataMemCaseSound Release` for explicit
data-memory programs.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

/-! ## 1. `LowEq` preservation across pure `Prog` prefixes -/

private theorem lowEq_setRegs {D : Nat → Prop} {fp : Footprint} {g1 g2 : Regs → Regs}
    (hfr1 : fp.Frames g1) (hfr2 : fp.Frames g2)
    (hfp : ∀ l ∈ fp, isUserContentFootprintLoc l = true)
    {s1 s2 : State} (hlow : LowEq D s1 s2) :
    LowEq D { s1 with regs := g1 s1.regs } { s2 with regs := g2 s2.regs } where
  regs := frames_userContent_preserves hfr1 hfr2 hfp hlow.regs
  mem := hlow.mem
  rest := by
    have hr := hlow.rest
    cases s1; cases s2; cases hr; rfl

private theorem lowEq_occLabel {D : Nat → Prop} (k : Nat) {s1 s2 : State} (hlow : LowEq D s1 s2) :
    ∃ l u1 u2,
      (PreSail.occLabel k : SailM ChoiceLabel) s1 = .ok l u1 ∧
      (PreSail.occLabel k : SailM ChoiceLabel) s2 = .ok l u2 ∧
      u1.events = s1.events ∧ u2.events = s2.events ∧ LowEq D u1 u2 := by
  have hr := hlow.rest
  cases s1; cases s2; cases hr
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, ⟨hlow.regs, hlow.mem, rfl⟩⟩

private theorem lowEq_skipSites {D : Nat → Prop} (ks : List Nat) {s1 s2 t1 t2 : State}
    (hlow : LowEq D s1 s2)
    (h1 : skipSites ks s1 = .ok () t1) (h2 : skipSites ks s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  induction ks generalizing s1 s2 with
  | nil =>
    simp only [skipSites, pure, EStateM.pure] at h1 h2
    cases h1; cases h2
    exact ⟨rfl, rfl, hlow⟩
  | cons k ks ih =>
    obtain ⟨l, u1, u2, ho1, ho2, he1, he2, hlow'⟩ := lowEq_occLabel k hlow
    simp only [skipSites, bind, EStateM.bind, ho1] at h1
    simp only [skipSites, bind, EStateM.bind, ho2] at h2
    obtain ⟨ht1, ht2, hlowT⟩ := ih hlow' h1 h2
    exact ⟨ht1.trans he1, ht2.trans he2, hlowT⟩

/-! ## 2. Single-step paired execution for `Mem.Call` / `ProfOp` / `isDataMemGuardCall` -/

/-- Structural discipline for an `.explicitDataMem` program:
* Every `setRegs` writes only EL0 user-content locations.
* Every `skip`/`peek`/`test`/`choose` branch depends only on public state.
* Every `.call` is either an entry-guard/SP-alignment-fault call (impossible on `.ok`),
  a `ProfOp` call (zero events, preserves `LowEq`), or a `Mem.Call` whose continuation
  is paired under the call's `EventsPrefix` and `dataVATrace` split. -/
def DataMemProg (Release : State → Prop) : Prog → Prop
  | .done => True
  | .setRegs _ fp _ k =>
      (∀ l ∈ fp, isUserContentFootprintLoc l = true) ∧ DataMemProg Release k
  | .bump _ k => DataMemProg Release k
  | .skip ks k =>
      (∀ r1 r2, UserContentRegsEq r1 r2 → ks r1 = ks r2) ∧ DataMemProg Release k
  | .peek f k =>
      (∀ r1 r2, UserContentRegsEq r1 r2 → f r1 = f r2) ∧ (∀ v, DataMemProg Release (k v))
  | .choose _ u k =>
      (∀ l s1 s2 v1 v2, s1.choiceState = s2.choiceState →
        u.run l s1 = .ok v1 s1 → u.run l s2 = .ok v2 s2 → v1 = v2) ∧
      (∀ v, DataMemProg Release (k v))
  | .test c t e =>
      (∀ s1 s2, UserContentRegsEq s1.regs s2.regs → c s1 = c s2) ∧
      DataMemProg Release t ∧ DataMemProg Release e
  | .call c k =>
      (∀ s1 s2, UserContentRegsEq s1.regs s2.regs →
        (isDataMemGuardCall (c s1).kind = true) ∨
        (∀ (D : Nat → Prop) (u1 u2 : State) (v1 v2),
          ProfileCallPairSound →
          LowEq D s1 s2 →
          (c s1).run s1 = .ok v1 u1 →
          (c s2).run s2 = .ok v2 u2 →
          u1.events = s1.events ∧ u2.events = s2.events ∧ LowEq D u1 u2 ∧
          DataMemProg Release (k v1) ∧ v1 = v2) ∨
        (∀ (D : Nat → Prop) (t1 t2 u1 u2 : State) (v1 v2),
          WalkLeakDetermined Release →
          MemCallPairSound Release →
          LowEq D s1 s2 →
          (c s1).run s1 = .ok v1 u1 →
          (c s2).run s2 = .ok v2 u2 →
          (k v1).run u1 = .ok () t1 →
          (k v2).run u2 = .ok () t2 →
          (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
          dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2) →
          maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
          t1.regs._PC = t2.regs._PC →
          EventsPrefix s1 u1 ∧ EventsPrefix u1 t1 ∧
          EventsPrefix s2 u2 ∧ EventsPrefix u2 t2 ∧
          (eventDelta s1 u1).map eraseValue = (eventDelta s2 u2).map eraseValue ∧
          (eventDelta u1 t1).map eraseValue = (eventDelta u2 t2).map eraseValue ∧
          LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2))
  | .raise _ => True

/-- Full `Prog` structural induction lifting `WalkLeakDetermined Release`, `MemCallPairSound`,
`ProfileCallPairSound`, `dataMemGuardCall_noOk`, and `frames_userContent_preserves` across
every `Prog` constructor to prove `ActionLeakPreserved p.run`. -/
theorem prog_dataMem_actionLeakPreserved {Release : State → Prop} (p : Prog)
    (hdp : DataMemProg Release p)
    (hWalk : WalkLeakDetermined Release)
    (hMemCall : MemCallPairSound Release)
    (hProfCall : ProfileCallPairSound) :
    ∀ {r1 r2 : State → Prop} (D : Nat → Prop) (s1 s2 t1 t2 : State),
      ProgSafeOn r1 p → ProgSafeOn r2 p → r1 s1 → r2 s2 →
      LowEq D s1 s2 →
      p.run s1 = .ok () t1 →
      p.run s2 = .ok () t2 →
      (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
      dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2) →
      maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
      t1.regs._PC = t2.regs._PC →
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
        LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  induction p with
  | done =>
    intro r1 r2 D s1 s2 t1 t2 _ _ _ _ hlow h1 h2 _ _ _ _
    simp only [Prog.run, pure, EStateM.pure] at h1 h2
    cases h1; cases h2
    have hd1 : eventDelta s1 s1 = [] := eventDelta_of_append (by simp)
    have hd2 : eventDelta s2 s2 = [] := eventDelta_of_append (by simp)
    refine ⟨by rw [hd1, hd2], hlow.mono (fun _ h => .inl h)⟩
  | setRegs g fp frames k ih =>
    rcases hdp with ⟨hfp, hdk⟩
    intro r1 r2 D s1 s2 t1 t2 hs1 hs2 hr1 hr2 hlow h1 h2 hnd hdata hmaint hpc
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      set, MonadStateOf.set, EStateM.set] at h1 h2
    have hlow' := lowEq_setRegs (frames s1) (frames s2) hfp hlow
    exact ih hdk D { s1 with regs := g s1 s1.regs } { s2 with regs := g s2 s2.regs } t1 t2
      hs1 hs2 ⟨s1, hr1, rfl⟩ ⟨s2, hr2, rfl⟩ hlow' h1 h2 hnd hdata hmaint hpc
  | bump site k ih =>
    intro r1 r2 D s1 s2 t1 t2 hs1 hs2 hr1 hr2 hlow h1 h2 hnd hdata hmaint hpc
    obtain ⟨l, u1, u2, ho1, ho2, he1, he2, hlow'⟩ := lowEq_occLabel site hlow
    simp only [Prog.run, bind, EStateM.bind, ho1] at h1
    simp only [Prog.run, bind, EStateM.bind, ho2] at h2
    have hed1 : eventDelta s1 t1 = eventDelta u1 t1 := by simp [eventDelta, he1]
    have hed2 : eventDelta s2 t2 = eventDelta u2 t2 := by simp [eventDelta, he2]
    rw [hed1] at hnd hdata hmaint ⊢
    rw [hed2] at hdata hmaint ⊢
    exact ih hdp D u1 u2 t1 t2 hs1 hs2 ⟨s1, l, hr1, ho1⟩ ⟨s2, l, hr2, ho2⟩ hlow' h1 h2 hnd hdata hmaint hpc
  | skip ks k ih =>
    rcases hdp with ⟨hks, hdk⟩
    intro r1 r2 D s1 s2 t1 t2 hs1 hs2 hr1 hr2 hlow h1 h2 hnd hdata hmaint hpc
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h1 h2
    rw [← hks s1.regs s2.regs hlow.regs] at h2
    cases o1 : skipSites (ks s1.regs) s1 with
    | error e u => rw [o1] at h1; cases h1
    | ok a1 u1 =>
      cases o2 : skipSites (ks s1.regs) s2 with
      | error e u => rw [o2] at h2; cases h2
      | ok a2 u2 =>
        rw [o1] at h1; rw [o2] at h2; dsimp only at h1 h2
        obtain ⟨he1, he2, hlow'⟩ := lowEq_skipSites (ks s1.regs) hlow o1 o2
        have hed1 : eventDelta s1 t1 = eventDelta u1 t1 := by simp [eventDelta, he1]
        have hed2 : eventDelta s2 t2 = eventDelta u2 t2 := by simp [eventDelta, he2]
        have o2' : skipSites (ks s2.regs) s2 = .ok () u2 := by
          rw [← hks s1.regs s2.regs hlow.regs]; exact o2
        rw [hed1] at hnd hdata hmaint ⊢
        rw [hed2] at hdata hmaint ⊢
        exact ih hdk D u1 u2 t1 t2 hs1 hs2 ⟨s1, hr1, o1⟩ ⟨s2, hr2, o2'⟩ hlow' h1 h2 hnd hdata hmaint hpc
  | peek f k ih =>
    rcases hdp with ⟨hf, hdk⟩
    intro r1 r2 D s1 s2 t1 t2 hs1 hs2 hr1 hr2 hlow h1 h2 hnd hdata hmaint hpc
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h1 h2
    rw [← hf s1.regs s2.regs hlow.regs] at h2
    exact ih (f s1.regs) (hdk _) D s1 s2 t1 t2 (hs1 _) (hs2 _)
      ⟨hr1, rfl⟩ ⟨hr2, (hf s1.regs s2.regs hlow.regs).symm⟩ hlow h1 h2 hnd hdata hmaint hpc
  | choose site u k ih =>
    rcases hdp with ⟨hdet, hdk⟩
    intro r1 r2 D s1 s2 t1 t2 hs1 hs2 hr1 hr2 hlow h1 h2 hnd hdata hmaint hpc
    obtain ⟨l, u1, u2, ho1, ho2, he1, he2, hlow'⟩ := lowEq_occLabel site hlow
    have hu : u.Safe := hs1.1 ⟨s1, hr1⟩
    obtain ⟨v1, hv1⟩ := undef_pure u hu l u1
    obtain ⟨v2, hv2⟩ := undef_pure u hu l u2
    have hveq : v1 = v2 := hdet l u1 u2 v1 v2 hlow'.choiceState hv1 hv2
    subst hveq
    simp only [Prog.run, bind, EStateM.bind, ho1, hv1] at h1
    simp only [Prog.run, bind, EStateM.bind, ho2, hv2] at h2
    have hed1 : eventDelta s1 t1 = eventDelta u1 t1 := by simp [eventDelta, he1]
    have hed2 : eventDelta s2 t2 = eventDelta u2 t2 := by simp [eventDelta, he2]
    rw [hed1] at hnd hdata hmaint ⊢
    rw [hed2] at hdata hmaint ⊢
    exact ih v1 (hdk v1) D u1 u2 t1 t2 (hs1.2 v1) (hs2.2 v1)
      ⟨s1, l, u1, hr1, ho1, hv1⟩ ⟨s2, l, u2, hr2, ho2, hv2⟩ hlow' h1 h2 hnd hdata hmaint hpc
  | test c t' e' iht ihe =>
    rcases hdp with ⟨hc, hdt, hde⟩
    intro r1 r2 D s1 s2 t1 t2 hs1 hs2 hr1 hr2 hlow h1 h2 hnd hdata hmaint hpc
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h1 h2
    rw [← hc s1 s2 hlow.regs] at h2
    cases hb : c s1
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact ihe hde D s1 s2 t1 t2 hs1.2 hs2.2 ⟨hr1, hb⟩ ⟨hr2, (hc s1 s2 hlow.regs).symm.trans hb⟩ hlow h1 h2 hnd hdata hmaint hpc
    · simp only [hb, ↓reduceIte] at h1 h2
      exact iht hdt D s1 s2 t1 t2 hs1.1 hs2.1 ⟨hr1, hb⟩ ⟨hr2, (hc s1 s2 hlow.regs).symm.trans hb⟩ hlow h1 h2 hnd hdata hmaint hpc
  | call c k ih =>
    intro r1 r2 D s1 s2 t1 t2 hs1 hs2 hr1 hr2 hlow h1 h2 hnd hdata hmaint hpc
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h1 h2
    cases o1 : (c s1).run s1 with
    | error e u => rw [o1] at h1; cases h1
    | ok v1 u1 =>
      cases o2 : (c s2).run s2 with
      | error e u => rw [o2] at h2; cases h2
      | ok v2 u2 =>
        rw [o1] at h1; rw [o2] at h2; dsimp only at h1 h2
        rcases hdp s1 s2 hlow.regs with hguard | hprof | hmem
        · exact False.elim (dataMemGuardCall_noOk (c s1) hguard s1 v1 u1 o1)
        · obtain ⟨he1, he2, hlow', hdk1, hv⟩ :=
            hprof D u1 u2 v1 v2 hProfCall hlow o1 o2
          subst hv
          have hed1 : eventDelta s1 t1 = eventDelta u1 t1 := by simp [eventDelta, he1]
          have hed2 : eventDelta s2 t2 = eventDelta u2 t2 := by simp [eventDelta, he2]
          rw [hed1] at hnd hdata hmaint ⊢
          rw [hed2] at hdata hmaint ⊢
          exact ih v1 hdk1 D u1 u2 t1 t2 (hs1.2 v1) (hs2.2 v1) ⟨s1, hr1, o1⟩ ⟨s2, hr2, o2⟩ hlow' h1 h2 hnd hdata hmaint hpc
        · obtain ⟨hp1a, hp1b, hp2a, hp2b, hevA, hevB, hlowT⟩ :=
            hmem D t1 t2 u1 u2 v1 v2 hWalk hMemCall hlow o1 o2 h1 h2 hnd hdata hmaint hpc
          refine ⟨?_, hlowT⟩
          rw [hp1a.eventDelta_append hp1b, hp2a.eventDelta_append hp2b,
            eraseValue_append, eraseValue_append, hevA, hevB]
  | raise e =>
    intro r1 r2 D s1 s2 t1 t2 _ _ _ _ _ h1 _ _ _ _ _
    simp only [Prog.run] at h1
    cases h1


end IsaWitness.Std.Leak
end
