/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.Std.Kit.RangeFold

public section

/-! The rank sampled by `C27bSelect` is smaller than the number of allowed
indices. Its second model loop therefore returns an allowed index before
the final `Unreachable`. An empty mask fails the preceding assertion. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.Census
set_option autoImplicit false

private def count (hit : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if hit start then 1 else 0) + count hit (start + 1) n


private def countStep (hit : Int → Bool) (i a : Int) : SailME Int (ForInStep Int) :=
  pure (.yield (if hit i then a + 1 else a))

private theorem countLoop (hit : Int → Bool) (n : Nat) (s : State)
    (start remaining : Nat) (h : start + remaining = n) (acc : Int)
    (modular : (↑start - (RangeFold.bounds n).start) % (RangeFold.bounds n).step = 0) :
    ExceptT.run (IntRange.forIn'.loop (RangeFold.bounds n) (fun i _ a => countStep hit i a) acc start modular) s =
      .ok (.ok (acc + (count (fun (j : Nat) => hit j) start remaining : Int))) s := by
  induction remaining generalizing start acc with
  | zero =>
    have outside : ¬ (start : Int) ∈ RangeFold.bounds n := by rw [RangeFold.mem_bounds]; omega
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside]
    simp [count, pure, ExceptT.pure, EStateM.pure]
  | succ k ih =>
    have inside : (start : Int) ∈ RangeFold.bounds n := RangeFold.mem_bounds.mpr ⟨by omega, by omega⟩
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left inside]
    let next := if hit start then acc + 1 else acc
    have hn : (start + 1) + k = n := by omega
    have hm : (↑(start + 1 : Nat) - (RangeFold.bounds n).start) % (RangeFold.bounds n).step = 0 := by
      simp [RangeFold.bounds]
    change ExceptT.run
      (IntRange.forIn'.loop (RangeFold.bounds n) (fun i _ a => countStep hit i a) next (start + 1 : Nat) hm) s = _
    rw [ih (start + 1) hn next hm]
    cases hh : hit start <;> simp [count, hh, next, Int.add_assoc]


private def selectStep (hit : Int → Bool) (i rank : Int) : SailME Int (ForInStep Int) :=
  if hit i then
    if rank == 0 then SailME.throw i else pure (.yield (rank - 1))
  else pure (.yield rank)

private theorem selectLoop (hit : Int → Bool) (n : Nat) (s : State)
    (start remaining rank : Nat) (h : start + remaining = n)
    (bound : rank < count (fun (j : Nat) => hit j) start remaining)
    (modular : (↑start - (RangeFold.bounds n).start) % (RangeFold.bounds n).step = 0) :
    ∃ i : Nat, start ≤ i ∧ i < n ∧ hit (i : Int) = true ∧
      ExceptT.run
        (IntRange.forIn'.loop (RangeFold.bounds n) (fun j _ r => selectStep hit j r) rank start modular) s =
        .ok (.error (.inr (i : Int))) s := by
  induction remaining generalizing start rank with
  | zero => simp [count] at bound
  | succ k ih =>
    have inside : (start : Int) ∈ RangeFold.bounds n := RangeFold.mem_bounds.mpr ⟨by omega, by omega⟩
    have hn : (start + 1) + k = n := by omega
    have hm : (↑(start + 1 : Nat) - (RangeFold.bounds n).start) % (RangeFold.bounds n).step = 0 := by
      simp [RangeFold.bounds]
    cases hh : hit start
    · simp [count, hh] at bound
      obtain ⟨i, hlo, hhi, hhit, hrun⟩ := ih (start + 1) rank hn bound hm
      refine ⟨i, by omega, hhi, hhit, ?_⟩
      have step : selectStep hit start rank = pure (.yield (rank : Int)) := by simp [selectStep, hh]
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left inside, step]
      exact hrun
    · cases rank with
      | zero =>
        refine ⟨start, by omega, by omega, hh, ?_⟩
        have step : selectStep hit start ((0 : Nat) : Int) = SailME.throw (start : Int) := by simp [selectStep, hh]
        rw [IntRange.forIn'.loop.eq_1, dite_eq_left inside, step]
        rfl
      | succ rank =>
        simp [count, hh] at bound
        obtain ⟨i, hlo, hhi, hhit, hrun⟩ := ih (start + 1) rank hn (by omega) hm
        refine ⟨i, by omega, hhi, hhit, ?_⟩
        have step : selectStep hit start (rank + 1 : Nat) = pure (.yield (rank : Int)) := by
          have nz : (rank : Int) + 1 ≠ 0 := by omega
          simp [selectStep, hh, nz]
        rw [IntRange.forIn'.loop.eq_1, dite_eq_left inside, step]
        exact hrun


private def hitMask (allowed : BitVec 256) (i : Int) : Bool :=
  BitVec.access allowed (Sail.Int.toNatChecked i) == 1#1

private def modelSelectStep (hit : Int → Bool) (i rank : Int) : SailME Int (ForInStep Int) := do
  if hit i then
    let next ← if rank == 0 then do
        SailME.throw i
        pure rank
      else pure (rank - 1)
    pure (.yield next)
  else
    let next ← pure rank
    pure (.yield next)

private def modelSelector (allowed : BitVec 256) : SailME Int Int := do
  let size ← do
    let count := 0
    let count ← forIn (RangeFold.bounds 256) count (countStep (hitMask allowed))
    pure count
  ArmFull.assert (decide (1 ≤ size)) "sail-inputs/27-armcert_c27b.sail:70.21-70.22"
  let rank ← do
    (fun n => Sail.Int.toNatChecked n) <$> undefined_range_at (← occLabel 541) 0 (size - 1)
  let _ ← do
    let residual ← forIn (RangeFold.bounds 256) (rank : Int) (modelSelectStep (hitMask allowed))
    pure residual
  ArmFull.Functions.Unreachable ()
  pure 0

private theorem modelSelector_eq (allowed : BitVec 256) :
    C27bSelect allowed = SailME.run (modelSelector allowed) := by
  unfold C27bSelect modelSelector
  congr 1
  simp only [bind_assoc, bind_pure, pure_bind]
  congr 1
  funext count
  congr 1
  funext ignored
  congr 1
  funext label
  congr 1
  funext rank
  congr 1
  congr 1
  funext index remaining
  simp only [modelSelectStep, hitMask, pure_bind]
  split <;> rename_i hit
  · split <;> rename_i zero
    · simp only [bind_assoc, pure_bind]
    · simp only [pure_bind]
  · rfl


private theorem modelSelectStep_eq (hit : Int → Bool) (i rank : Int) :
    modelSelectStep hit i rank = selectStep hit i rank := by
  by_cases h : hit i
  · by_cases r : rank = 0 <;> simp [modelSelectStep, selectStep, h, r, bind_pure_comp] <;> rfl
  · simp [modelSelectStep, selectStep, h] <;> rfl


private theorem runBindOk {α β : Type} {m : SailME Int α} {k : α → SailME Int β}
    {s t : State} {a : α} (hm : ExceptT.run m s = .ok (.ok a) t) :
    ExceptT.run (m >>= k) s = ExceptT.run (k a) t := by
  rw [ExceptT.run_bind]
  simp [bind, EStateM.bind, hm]

private theorem rankDraw_bounds (label : ChoiceLabel) (n : Nat) (positive : 0 < n) (s : State) :
    ∃ rank : Nat, rank < n ∧ undefined_range_at label 0 ((n : Int) - 1) s = .ok (rank : Int) s := by
  have nonneg : (0 : Int) ≤ (n : Int) - 1 := by omega
  unfold undefined_range_at PreSail.undefined_range_at
  rw [ite_eq_left nonneg]
  let value := oracleChoiceSource.chooseAt (.fin (((n : Int) - 1) - 0).toNat) label s.choiceState
  refine ⟨value.val, ?_, ?_⟩
  · have bound := value.isLt
    simp at bound
    omega
  · simp [PreSail.chooseAt, bind, EStateM.bind, pure, EStateM.pure, value]
    rfl


private theorem runBindEarly {α β : Type} {m : SailME Int α} {k : α → SailME Int β}
    {s t : State} {a : Int} (hm : ExceptT.run m s = .ok (.error (.inr a)) t) :
    ExceptT.run (m >>= k) s = .ok (.error (.inr a)) t := by
  rw [ExceptT.run_bind]
  simp [bind, EStateM.bind, hm]
  rfl


private theorem countForIn (hit : Int → Bool) (n : Nat) (s : State) :
    ExceptT.run (forIn (m := SailME Int) (RangeFold.bounds n) 0 (countStep hit)) s =
      .ok (.ok (count (fun i => hit i) 0 n : Int)) s := by
  change ExceptT.run (IntRange.forIn'.loop (RangeFold.bounds n)
    (fun i _ a => countStep hit i a) 0 ((0 : Nat) : Int) (by simp [RangeFold.bounds])) s = _
  simpa only [Int.zero_add] using countLoop hit n s 0 n (Nat.zero_add n) 0 (by simp [RangeFold.bounds])

private theorem selectForIn (hit : Int → Bool) (n rank : Nat) (s : State)
    (bound : rank < count (fun i => hit i) 0 n) :
    ∃ index : Nat, index < n ∧ hit index = true ∧
      ExceptT.run (forIn (m := SailME Int) (RangeFold.bounds n) (rank : Int) (modelSelectStep hit)) s =
      .ok (.error (.inr (index : Int))) s := by
  obtain ⟨i, _, hi, hb, hrun⟩ := selectLoop hit n s 0 n rank (Nat.zero_add _) bound (by simp [RangeFold.bounds])
  refine ⟨i, hi, hb, ?_⟩
  change ExceptT.run (IntRange.forIn'.loop (RangeFold.bounds n)
    (fun j _ r => modelSelectStep hit j r) rank ((0 : Nat) : Int) (by simp [RangeFold.bounds])) s = _
  simpa only [modelSelectStep_eq] using hrun


private theorem runLiftOk {α : Type} {m : SailM α} {s t : State} {value : α}
    (h : m s = .ok value t) : ExceptT.run (liftM m : SailME Int α) s = .ok (.ok value) t := by
  change ExceptT.run (ExceptT.lift m : SailME Int α) s = _
  rw [ExceptT.run_lift]
  simp [Functor.map, EStateM.map, h]

private theorem runMapOk {α β : Type} (f : α → β) {m : SailME Int α} {s t : State} {value : α}
    (h : ExceptT.run m s = .ok (.ok value) t) : ExceptT.run (f <$> m) s = .ok (.ok (f value)) t := by
  rw [map_eq_pure_bind, runBindOk h]
  rfl

private theorem drawRank_lifted (label : ChoiceLabel) (n : Nat) (s : State)
    (positive : 0 < n) :
    ∃ rank : Nat, rank < n ∧
      ExceptT.run (Sail.Int.toNatChecked <$>
        (liftM (undefined_range_at label 0 ((n : Int) - 1)) : SailME Int Int)) s =
        .ok (.ok rank) s := by
  obtain ⟨rank, hb, hrank⟩ := rankDraw_bounds label n positive s
  refine ⟨rank, hb, ?_⟩
  have h := runMapOk Sail.Int.toNatChecked (runLiftOk hrank)
  simpa [Sail.Int.toNatChecked] using h

private theorem selectMask_positive (allowed : BitVec 256) (s : State)
    (positive : 0 < count (fun (i : Nat) => hitMask allowed i) 0 256) :
    ∃ index : Nat, ∃ t : State, index < 256 ∧ hitMask allowed index = true ∧
      C27bSelect allowed s = .ok (index : Int) t := by
  let hit := hitMask allowed
  let size := count (fun (i : Nat) => hit i) 0 256
  have countRun := countForIn hit 256 s
  let k := s.choiceOcc.getD 541 0
  let label := ChoiceLabel.occ 541 k
  let t := {s with choiceOcc := s.choiceOcc.insert 541 (k + 1)}
  obtain ⟨rank, hrank, draw⟩ := drawRank_lifted label size t positive
  obtain ⟨index, hi, hhit, selection⟩ := selectForIn hit 256 rank t hrank
  refine ⟨index, t, hi, hhit, ?_⟩
  have assertion : ExceptT.run
      (liftM (ArmFull.assert (decide ((1 : Int) ≤ (size : Int)))
        "sail-inputs/27-armcert_c27b.sail:70.21-70.22") : SailME Int Unit) s = .ok (.ok ()) s := by
    have bounded : (1 : Int) ≤ (size : Int) := by omega
    simp [ArmFull.assert, PreSail.assert, bounded]
    rfl
  have occurrence : ExceptT.run (liftM (occLabel 541) : SailME Int ChoiceLabel) s =
      .ok (.ok label) t := rfl
  rw [modelSelector_eq]
  have run : ExceptT.run (modelSelector allowed) s = .ok (.error (.inr (index : Int))) t := by
    unfold modelSelector
    simp only [pure_bind]
    rw [runBindOk countRun, runBindOk assertion, runBindOk occurrence, runBindOk draw,
      runBindEarly selection]
  simp [SailME.run, PreSail.PreSailME.run, bind, EStateM.bind, EStateM.pure, pure, run]


private theorem runBindFailure {α β : Type} {m : SailME Int α} {k : α → SailME Int β}
    {s t : State} {error : Sail.Error exception} (hm : ExceptT.run m s = .error error t) :
    ExceptT.run (m >>= k) s = .error error t := by
  rw [ExceptT.run_bind]
  simp [bind, EStateM.bind, hm]

theorem c27bSelect_ne_unreachable (allowed : BitVec 256) (s t : State) :
    C27bSelect allowed s ≠ .error .Unreachable t := by
  let hit := hitMask allowed
  let size := count (fun (i : Nat) => hit i) 0 256
  by_cases positive : 0 < size
  · obtain ⟨i, u, _, _, run⟩ := selectMask_positive allowed s positive
    simp [run]
  · have zero : size = 0 := Nat.eq_zero_of_not_pos positive
    have countRun : ExceptT.run (forIn (m := SailME Int) (RangeFold.bounds 256) 0 (countStep hit)) s =
        .ok (.ok (size : Int)) s := countForIn hit 256 s
    have stopped : ExceptT.run
        (liftM (ArmFull.assert (decide ((1 : Int) ≤ (size : Int)))
          "sail-inputs/27-armcert_c27b.sail:70.21-70.22") : SailME Int Unit) s =
        .error (.Assertion "sail-inputs/27-armcert_c27b.sail:70.21-70.22") s := by
      rw [zero]
      rfl
    have run : ExceptT.run (modelSelector allowed) s =
      .error (.Assertion "sail-inputs/27-armcert_c27b.sail:70.21-70.22") s := by
      unfold modelSelector
      simp only [pure_bind]
      rw [runBindOk countRun, runBindFailure stopped]
    rw [modelSelector_eq]
    simp [SailME.run, PreSail.PreSailME.run, bind, EStateM.bind, run]


private theorem count_positive_of_hit (hit : Nat → Bool) (start size index : Nat)
    (inRange : start ≤ index ∧ index < start + size) (selected : hit index = true) :
    0 < count hit start size := by
  induction size generalizing start with
  | zero => omega
  | succ size ih =>
    rw [count]
    by_cases here : index = start
    · subst index
      simp only [selected, ↓reduceIte]
      omega
    · have later := ih (start + 1) ⟨by omega, by omega⟩
      omega

theorem c27bSelect_ok_of_allowed (mask : BitVec 256) (witness : Nat) (inside : witness < 256)
    (allowed : mask.getLsbD witness = true) (s : State) :
    ∃ i t, C27bSelect mask s = .ok i t := by
  have hit : hitMask mask (witness : Int) = true := by
    have getEq : mask[witness]! = mask.getLsbD witness := by
      rw [getElem!_pos mask witness inside]
      rfl
    simp [hitMask, Sail.Int.toNatChecked, BitVec.access, getEq, allowed]
  have positive := count_positive_of_hit (fun (i : Nat) => hitMask mask i) 0 256 witness
    ⟨Nat.zero_le witness, by omega⟩ hit
  obtain ⟨i, t, _, _, run⟩ := selectMask_positive mask s positive
  exact ⟨i, t, run⟩


end IsaWitness.Std.Census
