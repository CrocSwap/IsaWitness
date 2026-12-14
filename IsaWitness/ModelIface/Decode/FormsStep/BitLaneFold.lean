/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# Pure `BitVec` lane-fold helpers (mechanically ported from v10 `BitLaneFold`; D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.ModelIface.Decode.FormsStep.SimdKit
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold

variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

theorem v10RangeFoldRun
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    {β : Type} (n : Nat) (body : Int → β → SailM (ForInStep β))
    (step : β → Nat → β)
    (h : ∀ i, i < n → ∀ acc s, body i acc s = .ok (.yield (step acc i)) s)
    (init : β) (s : State) :
    forIn (m := SailM) (RangeFold.bounds n) init body s =
      .ok ((List.range' 0 n).foldl step init) s :=
  rangeFold_run n body (fun i acc => step acc i) init s (fun i hi acc => h i hi acc s)

theorem v10RangeFoldRunN
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    {β : Type} (n : Nat) (body : Int → β → SailM (ForInStep β))
    (step : Nat → β → β)
    (h : ∀ i, i < n → ∀ acc s, body i acc s = .ok (.yield (step i acc)) s)
    (init : β) (s : State) :
    forIn (m := SailM) (RangeFold.bounds n) init body s =
      .ok ((List.range' 0 n).foldl (fun b i => step i b) init) s :=
  rangeFold_run n body step init s (fun i hi acc => h i hi acc s)

private theorem mem_boundsFrom {first size : Nat} {i : Int} :
    i ∈ RangeFold.boundsFrom first size ↔ (first : Int) ≤ i ∧ i < (first : Int) + size := by
  change (if (1 : Int) > 0 then (first : Int) ≤ i ∧ i ≤ (first : Int) + size - 1 else _) ∧
    (i - (first : Int)) % 1 = 0 ↔ _
  simp only [show (1 : Int) > 0 by decide, ↓reduceIte, Int.emod_one, and_true]
  omega

theorem v10RangeFoldFrom {β : Type} (first size : Nat)
    (body : Int → β → SailM (ForInStep β)) (step : Nat → β → β)
    (ok : ∀ (i : Nat), first ≤ i → i < first + size → ∀ b s,
      body i b s = .ok (.yield (step i b)) s) (init : β) (s : State) :
    (forIn (m := SailM) (RangeFold.boundsFrom first size) init body) s =
      .ok ((List.range' first size).foldl (fun b i => step i b) init) s := by
  have aux (remaining start : Nat) (hs : first ≤ start) (h : start + remaining = first + size)
      (b : β)
      (modular : (↑start - (RangeFold.boundsFrom first size).start) %
        (RangeFold.boundsFrom first size).step = 0) :
      IntRange.forIn'.loop (RangeFold.boundsFrom first size)
        (fun i _ b => body i b) b start modular s =
        .ok ((List.range' start remaining).foldl (fun b i => step i b) b) s := by
    induction remaining generalizing start b with
    | zero =>
      have hn : ¬ (start : Int) ∈ RangeFold.boundsFrom first size := by
        rw [mem_boundsFrom]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right hn]
      rfl
    | succ k ih =>
      have hend : start < first + size := by omega
      have hm : (start : Int) ∈ RangeFold.boundsFrom first size :=
        mem_boundsFrom.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left hm]
      simp only [bind, EStateM.bind, ok start hs hend, List.range'_succ, List.foldl_cons]
      have next : (start + 1 : Nat) + k = first + size := by omega
      exact ih (start + 1) (by omega) next (step start b) (by simp [RangeFold.boundsFrom])
  exact aux size first (Nat.le_refl first) rfl init (by simp [RangeFold.boundsFrom])

theorem fold_project {α β γ : Type} (xs : List γ) (proj : α → β)
    (stepA : α → γ → α) (stepB : β → γ → β)
    (comm : ∀ a x, proj (stepA a x) = stepB (proj a) x) (init : α) :
    proj (xs.foldl stepA init) = xs.foldl stepB (proj init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih => simp only [List.foldl_cons, ih, comm]


-- CORE: a finite lane fold yields a supplied target if each inserted word agrees with its lane.
theorem fold_exact {size count width : Nat} (fill : Nat → BitVec size)
    (sizePos : 0 < size) (covers : count * size = width) (source target : BitVec width)
    (bit_eq : ∀ j < count, ∀ i < size, (fill j).getLsbD i = target.getLsbD (j * size + i)) :
    (List.range' 0 count).foldl
      (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill j)) source = target := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let lane := i / size
  have split : lane * size + i % size = i := by
    simpa [lane, Nat.mul_comm] using Nat.div_add_mod i size
  have offset : i % size < size := Nat.mod_lt _ sizePos
  have laneBound : lane < count := by
    by_cases lt : lane < count
    · exact lt
    have h : count * size ≤ lane * size := Nat.mul_le_mul_right size (by omega)
    omega
  have laneCover : ∃ j ∈ List.range' 0 count, j * size ≤ i ∧ i < j * size + size := by
    refine ⟨lane, ?_, by omega, by omega⟩
    exact List.mem_range'.mpr ⟨lane, laneBound, by simp⟩
  have loop (lanes : List Nat) (old : BitVec width)
      (valid : ∀ j ∈ lanes, j < count)
      (ok : old.getLsbD i = target.getLsbD i ∨
        ∃ j ∈ lanes, j * size ≤ i ∧ i < j * size + size) :
      (lanes.foldl (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill j))
          old).getLsbD i =
        target.getLsbD i := by
    induction lanes generalizing old with
    | nil => rcases ok with h | ⟨_, hj, _⟩
             · exact h
             · cases hj
    | cons j rest ih =>
      simp only [List.foldl_cons]
      apply ih
      · intro k hmem
        exact valid k (List.mem_cons_of_mem j hmem)
      · rw [hVH.getWrite _ _ _ _ hi]
        split
        · rename_i hit
          left
          rw [bit_eq j (valid _ (List.mem_cons_self)) _ (by omega)]
          congr 1
          omega
        · rename_i miss
          rcases ok with h | ⟨k, membership, hit⟩
          · exact Or.inl h
          rcases List.mem_cons.mp membership with same | tail
          · subst k
            exact False.elim (miss hit)
          · exact Or.inr ⟨k, tail, hit⟩
  apply loop _ _ _ (.inr laneCover)
  intro j hj
  obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hj
  simpa using hk





-- CORE: any complete write schedule overwrites its seed, including schedules visited out of order.
theorem fold_seed_cover {index : Type} {size count width : Nat}
    (writes : List index) (target : index → Nat) (fill : index → BitVec size)
    (sizePos : 0 < size) (covers : count * size = width)
    (visited : ∀ lane < count, ∃ j ∈ writes, target j = lane) (a b : BitVec width) :
    writes.foldl (fun r j => Sail.BitVec.updateSubrange' r (target j * size) size (fill j)) a =
      writes.foldl (fun r j => Sail.BitVec.updateSubrange' r (target j * size) size (fill j)) b :=
          by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let lane := i / size
  have split : lane * size + i % size = i := by
    simpa [lane, Nat.mul_comm] using Nat.div_add_mod i size
  have offset : i % size < size := Nat.mod_lt _ sizePos
  have laneBound : lane < count := by
    by_cases lt : lane < count
    · exact lt
    have h : count * size ≤ lane * size := Nat.mul_le_mul_right size (by omega)
    omega
  obtain ⟨j, inWrites, destination⟩ := visited lane laneBound
  have laneCover : ∃ k ∈ writes, target k * size ≤ i ∧ i < target k * size + size := by
    refine ⟨j, inWrites, ?_⟩
    rw [destination]
    omega
  have aux (lanes : List index) (x y : BitVec width)
      (safe : x.getLsbD i = y.getLsbD i ∨
        ∃ j ∈ lanes, target j * size ≤ i ∧ i < target j * size + size) :
      (lanes.foldl (fun r j => Sail.BitVec.updateSubrange' r (target j * size) size (fill j))
          x).getLsbD i =
      (lanes.foldl (fun r j => Sail.BitVec.updateSubrange' r (target j * size) size (fill j))
          y).getLsbD i := by
    induction lanes generalizing x y with
    | nil => rcases safe with same | ⟨_, hNil, _⟩
             · exact same
             · cases hNil
    | cons j rest ih =>
      simp only [List.foldl_cons]
      apply ih
      simp only [hVH.getWrite _ _ _ _ hi]
      by_cases h_j : target j * size ≤ i ∧ i < target j * size + size
      · exact Or.inl (by simp only [ite_eq_left h_j])
      simp only [ite_eq_right h_j]
      rcases safe with same | ⟨k, member, hit⟩
      · exact Or.inl same
      rcases List.mem_cons.mp member with same | inTail
      · subst k
        exact False.elim (h_j hit)
      · exact Or.inr ⟨k, inTail, hit⟩
  exact aux writes a b (.inr laneCover)

-- CORE: a complete set of ordered lane writes overwrites every bit in the seed.
theorem fold_seed {size count width : Nat} (fill : Nat → BitVec size)
    (sizePos : 0 < size) (covers : count * size = width) (a b : BitVec width) :
    (List.range' 0 count).foldl (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill
        j)) a =
      (List.range' 0 count).foldl (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill
          j)) b :=
  fold_seed_cover (List.range' 0 count) id fill sizePos covers
    (fun j hj => ⟨j, List.mem_range'.mpr ⟨j, hj, by simp⟩, rfl⟩) a b

private theorem laneLo (lane size : Nat) :
    Sail.Int.toNatChecked ((lane : Int) * (size : Int)) = lane * size := by
  rw [Sail.Int.toNatChecked_of_nonneg _ (Int.mul_nonneg (by omega) (by omega))]
  exact Int.toNat_mul (by omega) (by omega)

private theorem laneHi (lane size : Nat) (pos : 0 < size) :
    Sail.Int.toNatChecked ((lane : Int) * (size : Int) + (size : Int) - 1) = lane * size + size -
        1 := by
  have lower : 1 ≤ lane * size + size := by omega
  have cast : ((lane * size + size - 1 : Nat) : Int) = (lane : Int) * (size : Int) + (size : Int)
      - 1 := by
    rw [Int.ofNat_sub lower]
    push_cast
    rfl
  rw [← cast]
  exact Sail.Int.toNatChecked_of_nonneg _ (Int.natCast_nonneg _)

theorem element_extract {width : Nat} (v : BitVec width) (lane size : Nat) (pos : 0 < size) :
    element v lane size = v.extractLsb' (lane * size) size := by
  let lo := Sail.Int.toNatChecked ((lane : Int) * (size : Int))
  let hi := Sail.Int.toNatChecked ((lane : Int) * (size : Int) + (size : Int) - 1)
  let extract (ends : Nat × Nat) : BitVec size :=
    Sail.BitVec.castWidth (Sail.BitVec.extractLsb v ends.2 ends.1)
  have equals : (lo, hi) = (lane * size, lane * size + size - 1) :=
    Prod.ext (laneLo lane size) (laneHi lane size pos)
  calc
    element v lane size = extract (lo, hi) := rfl
    _ = extract (lane * size, lane * size + size - 1) := congrArg extract equals
    _ = v.extractLsb' (lane * size) size := by
      have len : lane * size + size - 1 - lane * size + 1 = size := by omega
      exact (congrArg (fun k => (Sail.BitVec.castWidth (v.extractLsb' (lane * size) k) : BitVec
          size)) len).trans
        (Sail.BitVec.castWidth_eq _)

theorem insert_aligned {width : Nat} (v : BitVec width) (lane size : Nat) (pos : 0 < size)
    (word : BitVec size) :
    insert v lane size word = Sail.BitVec.updateSubrange' v (lane * size) size word := by
  let lo := Sail.Int.toNatChecked ((lane : Int) * (size : Int))
  let hi := Sail.Int.toNatChecked (((lane : Int) + 1) * (size : Int) - 1)
  let put (ends : Nat × Nat) : BitVec width :=
    Sail.BitVec.updateSubrange v ends.2 ends.1 (Sail.BitVec.castWidth word)
  have hi_eq : hi = lane * size + size - 1 := by
    unfold hi
    rw [Int.add_mul, Int.one_mul]
    exact laneHi lane size pos
  have equals : (lo, hi) = (lane * size, lane * size + size - 1) := Prod.ext (laneLo lane size)
      hi_eq
  calc
    insert v lane size word = put (lo, hi) := rfl
    _ = put (lane * size, lane * size + size - 1) := congrArg put equals
    _ = Sail.BitVec.updateSubrange' v (lane * size) size word := by
      have len : lane * size + size - 1 - lane * size + 1 = size := by omega
      exact (congrArg (fun k => Sail.BitVec.updateSubrange' v (lane * size) k
        (Sail.BitVec.castWidth word)) len).trans
        (congrArg (Sail.BitVec.updateSubrange' v (lane * size) size) (Sail.BitVec.castWidth_eq
            word))

theorem byteElement {width : Nat} (v : BitVec width) (lane : Nat) :
    element v lane 8 = v.extractLsb' (lane * 8) 8 :=
  element_extract v lane 8 (by decide)

theorem byteInsert {width : Nat} (v : BitVec width) (lane : Nat) (word : BitVec 8) :
    insert v lane 8 word = Sail.BitVec.updateSubrange' v (lane * 8) 8 word :=
  insert_aligned v lane 8 (by decide) word


end IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
