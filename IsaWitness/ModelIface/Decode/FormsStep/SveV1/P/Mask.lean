/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Mask

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Mask

theorem scan_run {α : Type} (n : Nat) (rev : Bool) (test : Int → Option α)
    (f : Int → Unit → SailME α (ForInStep Unit)) (s : State)
    (ok : ∀ i : Int, 0 ≤ i → i < n → (f i ()) s =
      .ok (match test i with
        | some b => .error (.inr b)
        | none => .ok (.yield ())) s) :
    (forIn (m := SailME α) (direction n rev) () f) s =
      .ok (match scan test (direction n rev).step n (direction n rev).start with
        | some b => .error (.inr b)
        | none => .ok ()) s := by
  let d := direction n rev
  have aux (k : Nat) (i : Int) (le : k ≤ n) (hi : i = if rev then (k : Int)-1 else (n : Int)-k)
      (modular : (i - d.start) % d.step = 0) :
      IntRange.forIn'.loop d (fun i _ u => f i u) () i modular s =
        .ok (match scan test d.step k i with
          | some b => .error (.inr b)
          | none => .ok ()) s := by
    induction k generalizing i with
    | zero =>
      have hn : ¬ i ∈ d := by
        change ¬ ((if d.step > 0 then d.start ≤ i ∧ i ≤ d.stop else d.stop ≤ i ∧ i ≤ d.start) ∧ _)
        cases rev <;> simp [d, direction] at hi ⊢ <;> omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right hn]
      rfl
    | succ k ih =>
      have bounds : 0 ≤ i ∧ i < n := by cases rev <;> simp at hi <;> omega
      have hm : i ∈ d := by
        change (if d.step > 0 then d.start ≤ i ∧ i ≤ d.stop else d.stop ≤ i ∧ i ≤ d.start) ∧ _
        refine ⟨?_, modular⟩
        cases rev <;> simp [d, direction] <;> omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left hm, scan]
      simp only [bind, ExceptT.bind, ExceptT.mk, EStateM.bind, ok i bounds.1 bounds.2]
      cases h : test i with
      | some b => rfl
      | none =>
        apply ih _ (by omega)
        cases rev <;> simp [d, direction] at hi ⊢ <;> omega
  exact aux n d.start (by omega) (by cases rev <;> simp [d, direction]) (by simp)

theorem predicate_run {p : Nat} (x : BitVec p) (w i : Int) (s : State)
    (valid : w ∈ [8,16,32,64])
    (bound : 0 ≤ i * (Int.ediv (Sail.Int.toNatChecked w) 8) ∧
      i * (Int.ediv (Sail.Int.toNatChecked w) 8) < p) :
    ActivePredicateElement x i w s = .ok (atBit x w i == 1#1) s ∧
    PredicateElement x i w s = .ok (atBit x w i) s := by
  have ok : ((w == 8) || ((w == 16) || ((w == 32) || ((w == 64) || (w == 128))))) = true := by
    simp at valid
    rcases valid with rfl | rfl | rfl | rfl <;> decide
  simp only [ActivePredicateElement, PredicateElement, ok, Sail.BitVec.length, atBit,
    ArmFull.assert, PreSail.assert, bind, EStateM.bind, pure, EStateM.pure]
  simp [bound.1, bound.2, EStateM.pure]

theorem geometry (p : Nat) (w : Int) (valid : w ∈ [8,16,32,64]) :
    ∃ n : Nat, fdiv_int p (fdiv_int w 8) = n ∧ ∀ i : Int, 0 ≤ i → i < n →
      0 ≤ i * (Int.ediv (Sail.Int.toNatChecked w) 8) ∧
      i * (Int.ediv (Sail.Int.toNatChecked w) 8) < p := by
  have positive : 0 < fdiv_int w 8 := by
    simp at valid
    rcases valid with rfl | rfl | rfl | rfl <;> decide
  have eq : fdiv_int p (fdiv_int w 8) = (p : Int) / (fdiv_int w 8) := by
    generalize hd : fdiv_int w 8 = d at *
    simp [fdiv_int, show ¬ (p : Int) < 0 by omega, show ¬ d < 0 by omega,
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg p)]
  refine ⟨((p : Int) / (fdiv_int w 8)).toNat, eq.trans (Int.toNat_of_nonneg
    (Int.ediv_nonneg (by omega) (Int.le_of_lt positive))).symm, ?_⟩
  intro i hi hn
  simp at valid
  rcases valid with rfl | rfl | rfl | rfl
  · rw [show fdiv_int 8 8 = 1 by decide] at hn
    rw [show Int.ediv (Sail.Int.toNatChecked 8) 8 = 1 by decide]
    omega
  · rw [show fdiv_int 16 8 = 2 by decide] at hn
    rw [show Int.ediv (Sail.Int.toNatChecked 16) 8 = 2 by decide]
    omega
  · rw [show fdiv_int 32 8 = 4 by decide] at hn
    rw [show Int.ediv (Sail.Int.toNatChecked 32) 8 = 4 by decide]
    omega
  · rw [show fdiv_int 64 8 = 8 by decide] at hn
    rw [show Int.ediv (Sail.Int.toNatChecked 64) 8 = 8 by decide]
    omega

end IsaWitness.Std.SveV1.Mask
