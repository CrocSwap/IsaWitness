/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
public import IsaWitness.Std.Kit.RangeFold
import all IsaWitness.Std.Kit.RangeFold.Defs

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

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
      have hn : ¬ (i : Int) ∈ RangeFold.bounds n := by rw [RangeFold.mem_bounds]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right hn, walk]
      exact last b t ht
    | succ k ih =>
      have lt : i < n := by omega
      have hm : (i : Int) ∈ RangeFold.bounds n := RangeFold.mem_bounds.mpr ⟨by omega, by omega⟩
      let rest := fun a => IntRange.forIn'.loop (RangeFold.bounds n)
        (fun i _ b => body i b) a (↑(i+1 : Nat)) (by simp [RangeFold.bounds]) >>= tail
      have h := next i lt b rest (walk step finish k (i+1))
        (fun a u hu => ih (i+1) (by omega) a u hu _) t ht
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left hm, walk, ← h]
      simp only [body, bind, EStateM.bind, pure, EStateM.pure]
      cases he : f i b t <;> rfl
  exact aux n 0 (by omega) init s hs (by simp [RangeFold.bounds])

end IsaWitness.Std.Forms.Sve.Bytes
end
