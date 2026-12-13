/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuCycleDirect
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldRun

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Event-counter index bounds at the model's profiling assertions.
The architectural event-counter bounds come from the existing `PmuCountersWellFormed` readiness
field.
The EL2-accessible count comes either from a five-bit register field or a constrained choice. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Census
set_option autoImplicit false

private theorem successful_undefined_range_bounds (l : ChoiceLabel) (lo hi : Int)
    (s t : State) (v : Int) (h : undefined_range_at l lo hi s = .ok v t) :
    lo ≤ v ∧ v ≤ hi := by
  change (PreSail.undefined_range_at l lo hi : SailM Int) s = .ok v t at h
  unfold PreSail.undefined_range_at at h
  split at h
  · rename_i hb
    obtain ⟨i, u, -, hp⟩ := Exception.bind_ok h
    simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at hp
    rw [← hp.1]
    have hiBound := i.isLt
    omega
  · simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h

private theorem constrained_integer_bounds (lo hi : Int) (which : Unpredictable) (s t : State)
    (c : Constraint) (v : Int) (h : ConstrainUnpredictableInteger lo hi which s = .ok (c, v) t) :
    lo ≤ v ∧ v ≤ hi := by
  unfold ConstrainUnpredictableInteger at h
  obtain ⟨_, _, -, h⟩ := Exception.bind_ok h
  obtain ⟨_, _, -, h⟩ := Exception.bind_ok h
  obtain ⟨_, _, -, h⟩ := Exception.bind_ok h
  obtain ⟨v0, _, hv, hp⟩ := Exception.bind_ok h
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq, Prod.mk.injEq] at hp
  rw [← hp.1.2]
  exact successful_undefined_range_bounds _ lo hi _ _ v0 hv

theorem pmu_loop_index_bounds (counters idx : Int) (hc : counters ≤ 31)
    (hm : idx ∈ [(0 : Nat):counters - 1:1]i) : 0 ≤ idx ∧ idx < 31 := by
  simp only [Membership.mem] at hm
  simp only [show (1 : Int) > 0 from by decide, ite_true, Int.emod_one, and_true] at hm
  omega

theorem pmu_chain_index_bounds (counters : Int) (idx : Nat) (hc : counters ≤ 31)
    (hi : (idx : Int) + 1 < counters) : 0 ≤ (idx : Int) + 1 ∧ (idx : Int) + 1 < 31 := by
  omega

private theorem draw_int_regs (site : Nat) (s t : State) (x : Int)
    (h : (do let label ← occLabel site; undefined_int_at label ()) s = .ok x t) :
    t.regs = s.regs := by
  obtain ⟨v, hv⟩ := undef_pure Undef.int trivial (nextLabel site s) (bumpState site s)
  simp only [Undef.run] at hv
  simp only [bind, EStateM.bind, occLabel_run, hv, EStateM.Result.ok.injEq] at h
  rw [← h.2]
  rfl

private theorem event_counter_choice_bounds (total : Int) (raw : BitVec 5) (useChoice : Bool)
    (s t : State) (count : Int) (ht : total ≤ 31)
    (h : (if useChoice then
      (do
        let answer ← ConstrainUnpredictableInteger 0 total .Unpredictable_PMUEVENTCOUNTER
        pure answer.2)
      else pure (raw.toNat : Int)) s = .ok count t) :
    0 ≤ count ∧ count ≤ 31 := by
  cases useChoice
  · simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    rw [← h.1]
    have := raw.isLt
    omega
  · simp only [↓reduceIte] at h
    obtain ⟨⟨constraint, drawn⟩, u, hd, hp⟩ := Exception.bind_ok h
    simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at hp
    rw [← hp.1]
    obtain ⟨hlo, hhi⟩ := constrained_integer_bounds 0 total .Unpredictable_PMUEVENTCOUNTER s u
        constraint drawn hd
    exact ⟨hlo, by omega⟩

theorem accessible_event_counter_bounds (s t : State) (count : Int)
    (hw : PmuCountersWellFormed s.regs)
    (h : AArch64_GetNumEventCountersAccessible () s = .ok count t) :
    0 ≤ count ∧ count ≤ 31 := by
  unfold AArch64_GetNumEventCountersAccessible at h
  obtain ⟨draw, u, hd, h⟩ := Exception.bind_ok h
  have hu := draw_int_regs 501 s u draw hd
  have hwNext : PmuCountersWellFormed u.regs := hu ▸ hw
  obtain ⟨total, u1, ht, h⟩ := Exception.bind_ok h
  rw [Debug.Off.getEventCounters_run] at ht
  cases ht
  obtain ⟨isLower, u2, -, h⟩ := Exception.bind_ok h
  cases isLower
  · simp only [Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure,
      EStateM.Result.ok.injEq] at h
    rw [← h.1]
    exact hwNext
  · simp only [↓reduceIte] at h
    obtain ⟨accessible, u3, ha, hp⟩ := Exception.bind_ok h
    simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at hp
    rw [← hp.1]
    obtain ⟨mdcr, u4, -, ha⟩ := Exception.bind_ok ha
    obtain ⟨useChoice, u5, -, ha⟩ := Exception.bind_ok ha
    exact event_counter_choice_bounds _ (_get_MDCR_EL2_Type_HPMN mdcr) useChoice u5 u3 accessible
        hwNext.2 ha

theorem event_counter_bounds (s t : State) (count : Int) (hw : PmuCountersWellFormed s.regs)
    (h : GetNumEventCounters () s = .ok count t) : 0 ≤ count ∧ count ≤ 31 := by
  rw [Debug.Off.getEventCounters_run] at h
  cases h
  exact hw

/-- Bounds for the event-counter branch of CountPMUEvents after its first assertion.
The cycle and instruction IDs both take separate branches. -/
theorem countPmu_event_index_bounds (s t : State) (total : Int) (idx : Nat)
    (hw : PmuCountersWellFormed s.regs)
    (hTotal : GetNumEventCounters () s = .ok total t)
    (valid : idx = CYCLE_COUNTER_ID ∨ (idx : Int) < total ∨ idx = INSTRUCTION_COUNTER_ID)
    (notCycle : idx ≠ CYCLE_COUNTER_ID) (notInstruction : idx ≠ INSTRUCTION_COUNTER_ID) :
    idx < 31 := by
  have ht := (event_counter_bounds s t total hw hTotal).2
  rcases valid with h | h | h
  · contradiction
  · omega
  · contradiction

theorem event_index_assert (idx bound : Int) (msg : String) (h : 0 ≤ idx ∧ idx < 31)
    (hb : 31 ≤ bound) : (ArmFull.assert ((0 ≤b idx) && (idx <b bound)) msg : SailM Unit) = pure ()
        := by
  have hlt : idx < bound := by omega
  simp [show (0 ≤b idx) = true from decide_eq_true h.1,
    show (idx <b bound) = true from decide_eq_true hlt, ArmFull.assert, PreSail.assert]


end IsaWitness.Std.Census
