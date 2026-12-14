/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Mask
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Bytes
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
variable [hRange : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]

/-- Relate an inclusive Sail element loop to a program, with a state
invariant only on successful iterations. Errors retain their exact state. -/
theorem walk_run {β : Type} (n : Nat) (inv : State → Prop)
    (f : Int → β → SailM β) (step : Nat → β → (β → Prog) → Prog)
    (tail : β → SailM Unit) (finish : β → Prog)
    (last : ∀ b s, inv s → tail b s = (finish b).run s)
    (next : ∀ i : Nat, i < n → ∀ b (m : β → SailM Unit) (p : β → Prog),
      (∀ a t, inv t → m a t = (p a).run t) →
      ∀ s, inv s → (f i b >>= m) s = (step i b p).run s)
    (init : β) (s : State) (hs : inv s) :
    (forIn (m := SailM) (RangeFold.bounds n) init (fun i b => do
      let a ← f i b
      pure (.yield a)) >>= tail) s = (walk step finish n 0 init).run s := by
  let body := fun (i : Int) (b : β) => do
    let a ← f i b
    pure (ForInStep.yield a)
  have aux (k i : Nat) (hi : i + k = n) (b : β) (t : State) (ht : inv t)
      (modular : (↑i - (RangeFold.bounds n).start) % (RangeFold.bounds n).step = 0) :
      (IntRange.forIn'.loop (RangeFold.bounds n) (fun i _ b => body i b) b i modular >>= tail) t =
        (walk step finish k i b).run t := by
    induction k generalizing i b t with
    | zero =>
      have hn : ¬ (i : Int) ∈ RangeFold.bounds n := by rw [hRange.mem_bounds]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right hn, walk]
      exact last b t ht
    | succ k ih =>
      have lt : i < n := by omega
      have hm : (i : Int) ∈ RangeFold.bounds n := hRange.mem_bounds.mpr ⟨by omega, by omega⟩
      let rest := fun a => IntRange.forIn'.loop (RangeFold.bounds n)
        (fun i _ b => body i b) a (↑(i+1 : Nat)) (by simp [RangeFold.bounds]) >>= tail
      have h := next i lt b rest (walk step finish k (i+1))
        (fun a u hu => ih (i+1) (by omega) a u hu _) t ht
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left hm, walk, ← h]
      simp only [body, bind, EStateM.bind, pure, EStateM.pure]
      cases he : f i b t <;> rfl
  exact aux n 0 (by omega) init s hs (by simp [RangeFold.bounds])

theorem active_run {p : Nat} (mask : BitVec p) (w i : Nat) (s : State)
    (valid : w ∈ [8,16,32,64])
    (lim : (i + 1) * Sail.Int.toNatChecked (Int.ediv w 8) ≤ p) :
    ActivePredicateElement mask i w s = .ok (Mask.active mask w i) s := by
  have hw : (w : Int) ∈ [8,16,32,64] := by simp at valid ⊢; omega
  apply (Mask.predicate_run mask w i s hw _).1
  simp at valid
  rcases valid with rfl | rfl | rfl | rfl
  · rw [show Sail.Int.toNatChecked (Int.ediv (8 : Nat) 8) = 1 by decide] at lim
    rw [show Int.ediv (Sail.Int.toNatChecked (8 : Nat)) 8 = 1 by decide]
    omega
  · rw [show Sail.Int.toNatChecked (Int.ediv (16 : Nat) 8) = 2 by decide] at lim
    rw [show Int.ediv (Sail.Int.toNatChecked (16 : Nat)) 8 = 2 by decide]
    omega
  · rw [show Sail.Int.toNatChecked (Int.ediv (32 : Nat) 8) = 4 by decide] at lim
    rw [show Int.ediv (Sail.Int.toNatChecked (32 : Nat)) 8 = 4 by decide]
    omega
  · rw [show Sail.Int.toNatChecked (Int.ediv (64 : Nat) 8) = 8 by decide] at lim
    rw [show Int.ediv (Sail.Int.toNatChecked (64 : Nat)) 8 = 8 by decide]
    omega

theorem store_bounds (vl w p : Nat) (hp : p = Sail.Int.toNatChecked (Int.ediv vl 8))
    (hw : w ∈ [8,16,32,64]) :
    Sail.Int.toNatChecked (Int.ediv vl w) * w ≤ vl ∧
      Sail.Int.toNatChecked (Int.ediv vl w) * Sail.Int.toNatChecked (Int.ediv w 8) ≤ p := by
  have div (a b : Nat) : Sail.Int.toNatChecked (Int.ediv a b) = a / b := by
    change Sail.Int.toNatChecked ((a : Int) / b) = _
    rw [← Int.natCast_ediv]
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast]
  subst p
  rw [div vl w, show Sail.Int.toNatChecked (Int.ediv w 8) = w / 8 from div w 8,
    show Sail.Int.toNatChecked (Int.ediv vl 8) = vl / 8 from div vl 8]
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_assoc]
  have exactSize : w / 8 * 8 = w := by
    simp at hw
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  rw [exactSize]
  exact Nat.div_mul_le_self _ _

end IsaWitness.Std.SveV1.Bytes
