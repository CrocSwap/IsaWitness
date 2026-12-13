/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import ArmFull

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Census verify rows: arithmetic cores

Model-error census rows whose assert holds by arithmetic over a finite parameter space (basis
`verify` in
`census/model-error-classes.tsv`). Each theorem states the arithmetic fact the row needs; the
remaining caller fact
(which parameters reach the assert) is cited in the row.
-/

open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.Census
set_option autoImplicit false

/-- `StageOA` (sail 20065/20066): for a leaf at level 0 to 3 with no contiguous hint (`csize = 0`),
or at level 1 to
3 with any contiguous size `ContiguousSize` returns (it asserts level >= 1), the output-address
split point
`TranslationSize + csize` lies in [1, 55]. The maximum, 55, is the 64KB level-0 leaf without 128-bit
descriptors. -/
theorem stageOA_msb_bounds (d128 : BitVec 1) (tgx : TGx) (level cs : Int)
    (h : (level ∈ ([0, 1, 2, 3] : List Int) ∧ cs = 0) ∨
      (level ∈ ([1, 2, 3] : List Int) ∧ cs ∈ ([2, 4, 5, 6, 7] : List Int))) :
    1 ≤ TranslationSize d128 tgx level + cs ∧ TranslationSize d128 tgx level + cs ≤ 55 := by
  have hd : d128 = 0#1 ∨ d128 = 1#1 := by
    rcases d128 with ⟨⟨n, hn⟩⟩
    rcases n with _ | _ | n
    · exact .inl rfl
    · exact .inr rfl
    · omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases hd with rfl | rfl <;> cases tgx <;>
    rcases h with ⟨rfl | rfl | rfl | rfl,
        rfl⟩ | ⟨rfl | rfl | rfl, rfl | rfl | rfl | rfl | rfl⟩ <;> decide

/-- `MAP_vPARTID` (sail 11619): the virtual PARTID index lies in [0, 64). `vpartid_max = 4 *
VPMR_MAX + 3 <= 31`
(VPMR_MAX has 3 bits), and an index above it is reduced modulo `vpartid_max + 1`. -/
theorem mapVPartid_virt_bounds (v : BitVec 16) (m : BitVec 3) :
    let mx : Int := Int.shiftl (m.toNat : Int) 2 + 3
    let virt : Int := if (v.toNat : Int) > mx then fmod_int v.toNat (mx + 1) else v.toNat
    0 ≤ virt ∧ virt < 64 := by
  intro mx virt
  have hm : m.toNat < 8 := m.isLt
  have hmx : mx = 4 * (m.toNat : Int) + 3 := by
    show Int.shiftl (m.toNat : Int) 2 + 3 = _
    simp only [Int.shiftl, Nat.iterate]; omega
  have hmx31 : mx ≤ 31 := by omega
  have hmx0 : 0 < mx + 1 := by omega
  show 0 ≤ (if (v.toNat : Int) > mx then fmod_int v.toNat (mx + 1) else v.toNat) ∧ _
  split
  · have hn : (0 : Int) ≤ v.toNat := by omega
    have hdiv : fdiv_int v.toNat (mx + 1) = Int.tdiv v.toNat (mx + 1) := by
      unfold fdiv_int; simp; omega
    have key : fmod_int v.toNat (mx + 1) = (v.toNat : Int) % (mx + 1) := by
      unfold fmod_int
      rw [hdiv, Int.tdiv_eq_ediv_of_nonneg hn]
      exact (Int.emod_def _ _).symm
    rw [key]
    have h1 := Int.emod_nonneg (v.toNat : Int) (by omega : mx + 1 ≠ 0)
    have h2 := Int.emod_lt_of_pos (v.toNat : Int) hmx0
    constructor <;> omega
  · omega

/-- `Auth` / `AddPAC` / `Strip` (sail 21630, 21634, 21638 and the matching AddPAC/Strip sites): with
`bottom_PAC_bit = 64 - TxSZ` for the 6-bit `TxSZ` that `AArch64_PACEffectiveTxSZ` returns (clamped
or raw),
`bottom_PAC_bit - 1` lies in [0, 64). -/
theorem pac_bottom_sub_one_bounds (w : BitVec 6) :
    0 ≤ (64 - (w.toNat : Int)) - 1 ∧ (64 - (w.toNat : Int)) - 1 < 64 := by
  have := w.isLt
  omega

/-- `Auth` / `AddPAC` / `Strip` under the guard `tbi && bottom_PAC_bit >= 55` failing with `tbi =
true`
(sail 21629, 21633 and the `<= 54` sites on the tbi path): `bottom_PAC_bit <= 54`, so both
`bottom_PAC_bit`
and `56 - bottom_PAC_bit - 1` lie in the asserted ranges. -/
theorem pac_bottom_tbi_bounds (w : BitVec 6) (hg : ¬ (64 - (w.toNat : Int) ≥ 55)) :
    (0 ≤ 64 - (w.toNat : Int) ∧ 64 - (w.toNat : Int) ≤ 54) ∧
      (0 ≤ (56 - (64 - (w.toNat : Int))) - 1 ∧ (56 - (64 - (w.toNat : Int))) - 1 < 64) := by
  have := w.isLt
  omega

/-- A fuel-bounded `while` loop with a pure condition and a pure body does not exhaust its fuel when
a measure
strictly decreases on every taken iteration and starts below the fuel. Generic core of the census
loop rows. -/
theorem sailWhileFuelM_pure_terminates {m : Type → Type} [Monad m] [LawfulMonad m] [MonadLiftT SailM
    m]
    {α : Type} (c : α → Bool) (g : α → α) (μ : α → Nat) (hdec : ∀ x, c x = true → μ (g x) < μ x) :
    ∀ (fuel : Nat) (x : α), μ x < fuel →
      ∃ v, c v = false ∧ sailWhileFuelM (m := m) fuel (fun y => pure (c y)) x (fun y => pure (g y))
          = pure v := by
  intro fuel
  induction fuel with
  | zero => intro x h; omega
  | succ n ih =>
    intro x hx
    unfold sailWhileFuelM
    by_cases hc : c x = true
    · obtain ⟨v, hv, he⟩ := ih (g x) (by have := hdec x hc; omega)
      exact ⟨v, hv, by simp [hc, he]⟩
    · exact ⟨x, by simpa using hc, by simp [hc]⟩

/-- The model's `Int ^ Int` agrees with `Nat` exponentiation on natural exponents. -/
theorem int_pow_natCast (n : Nat) : (2 : Int) ^ (n : Int) = 2 ^ n := rfl

/-- `FloorPow2` (sail 6832-6842): for `0 < x < 2^20` the doubling loop from `n = 1` exits within its
fuel
(1048576), so the fuel-exhaustion error is unreachable. The callers pass vector lengths and cycle
counts below
`2^20`. -/
theorem floorPow2_loop_terminates {m : Type → Type} [Monad m] [LawfulMonad m] [MonadLiftT SailM m]
    (x : Int) (hx : x < 2 ^ 20) :
    ∃ v : Int, decide (x ≥ (2 : Int) ^ v) = false ∧
      sailWhileFuelM (m := m) 1048576 (fun n => pure (decide (x ≥ (2 : Int) ^ n))) 1
        (fun n => pure (n + 1)) = pure v := by
  refine sailWhileFuelM_pure_terminates (fun n => decide (x ≥ (2 : Int) ^ n)) (fun n => n + 1)
    (fun n => (21 - n).toNat) ?_ 1048576 1 (by decide)
  intro n hn
  simp only [decide_eq_true_eq] at hn
  show (21 - (n + 1)).toNat < (21 - n).toNat
  by_cases h0 : n < 0
  · omega
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k := ⟨n.toNat, by omega⟩
    rw [int_pow_natCast] at hn
    have hk : k < 20 := by
      refine Nat.lt_of_not_le fun hk => ?_
      have h1 : (2 : Nat) ^ 20 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have h2 : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by simp
      have h3 : ((2 ^ 20 : Nat) : Int) = (2 : Int) ^ 20 := by simp
      omega
    omega

/-- `floorPow2_loop_terminates` stated on the loop term exactly as `FloorPow2` builds it. -/
theorem floorPow2_loop_terminates_model (x : Int) (hx : x < 2 ^ 20) :
    ∃ v : Int, sailWhileFuelM (m := SailM) 1048576 (fun n =>
        pure (x ≥b (fun (x y : Int) => x ^ y) 2 n)) 1
      (fun n => pure ((fun (x y : Int) => x + y) n 1)) = pure v := by
  obtain ⟨v, -, h⟩ := floorPow2_loop_terminates (m := SailM) x hx
  exact ⟨v, h⟩

/-- `BranchEncCycleCount` (the shift loop, entered with `2^8 <= cc < 2^20`): halving `cc` while `cc
>= 2^9`
exits within the fuel (1048576), stated on the loop term as the model builds it. -/
theorem branchEncCycleCount_loop_terminates (E : BitVec 6) (cc : Int) (hcc : cc < 2 ^ 20) :
    ∃ v : BitVec 6 × Int, sailWhileFuelM (m := SailM) (fuel := 1048576)
      (fun (E, cc) => (pure (cc ≥b ((fun (x y : Int) => x ^ y) 2 9)))) (E, cc)
      (fun (E, cc) => do
        (pure (let E : (BitVec 6) := (BitVec.addInt E 1)
          let cc : Int := (fdiv_int cc 2)
          (E, cc) : ((BitVec 6) × Int)))) = pure v := by
  have hdec : ∀ p : BitVec 6 × Int, decide (p.2 ≥ (2 : Int) ^ (9 : Int)) = true →
      (fdiv_int p.2 2).toNat < p.2.toNat := by
    rintro ⟨_, c⟩ h
    simp only [decide_eq_true_eq] at h
    have h9 : (2 : Int) ^ (9 : Int) = 512 := rfl
    rw [h9] at h
    have : fdiv_int c 2 = Int.tdiv c 2 := by unfold fdiv_int; simp; omega
    rw [this, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega
  obtain ⟨v, -, h⟩ := sailWhileFuelM_pure_terminates (m := SailM)
    (fun p : BitVec 6 × Int => decide (p.2 ≥ (2 : Int) ^ (9 : Int)))
    (fun p => (BitVec.addInt p.1 1, fdiv_int p.2 2)) (fun p => p.2.toNat) hdec 1048576 (E, cc)
    (by simp only; omega)
  exact ⟨v, h⟩

/-- (v2.5) `GetPendingPhysicalSError` (FaultScan, `census/fault-scan.tsv`): the pending SError
record it returns
carries `Fault_AsyncExternal` or `Fault_AsyncParity`, never `Fault_None`. The helpers asserting
`statuscode !=
Fault_None` (`IsExternalAbort`, `IsSecondStage`, `IsExternalSyncAbort`, `IsDebugException`) are
reached from it through
`AArch64_PhysicalSErrorSyndrome` -> `AArch64_PEErrorState`. -/
theorem getPendingPhysicalSError_nn {s s'} {r : FaultRecord}
    (h : GetPendingPhysicalSError () s = EStateM.Result.ok r s') : r.statuscode ≠ Fault.Fault_None
        := by
  unfold GetPendingPhysicalSError at h
  simp only [bind, EStateM.bind, pure, EStateM.pure] at h
  split at h <;> try (cases h; done)
  split at h <;> try (cases h; done)
  rename_i v _ _
  split at h <;> try (cases h; done)
  cases h
  cases v <;> simp

/-- `TestEventCNTP` / `TestEventCNTV` (sail 18373 / 18424): the event-stream bit index `n` is the
4-bit `EVNTI`
field, plus 8 when `EVNTIS` scales it, so it lies in [0, 64). -/
theorem eventStream_n_bounds (evnti : BitVec 4) (scaled : Bool) :
    let n : Int := if scaled then (evnti.toNat : Int) + 8 else (evnti.toNat : Int)
    0 ≤ n ∧ n < 64 := by
  intro n
  have h : evnti.toNat < 16 := evnti.isLt
  cases scaled <;> simp only [n] <;> omega

end IsaWitness.Std.Census

