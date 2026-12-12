/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.RangeFold
import all IsaWitness.Std.Kit.RangeFold.Defs
public import IsaWitness.Std.Model.BtiStep.Defs
import all IsaWitness.Std.Model.BtiStep.Defs

public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

theorem runBumps {β : Type} (n site : Nat) (f : Int → β → SailM (ForInStep β))
    (step : Nat → β → β)
    (ok : ∀ (i : Nat), i < n → ∀ b s, f i b s = .ok (.yield (step i b)) (bumpState site s))
    (init : β) (s : State) :
    (forIn (m := SailM) (RangeFold.bounds n) init f) s =
      .ok ((List.range' 0 n).foldl (fun b i => step i b) init)
        (BtiStep.bumpsState (List.replicate n site) s) := by
  have aux (remaining start : Nat) (h : start + remaining = n) (b : β) (t : State)
      (modular : (↑start - (RangeFold.bounds n).start) % (RangeFold.bounds n).step = 0) :
      IntRange.forIn'.loop (RangeFold.bounds n) (fun i _ b => f i b) b start modular t =
        .ok ((List.range' start remaining).foldl (fun b i => step i b) b)
          (BtiStep.bumpsState (List.replicate remaining site) t) := by
    induction remaining generalizing start b t with
    | zero =>
      have hn : ¬ (start : Int) ∈ RangeFold.bounds n := by rw [RangeFold.mem_bounds]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right hn]
      rfl
    | succ k ih =>
      have hend : start < n := by omega
      have hm : (start : Int) ∈ RangeFold.bounds n := RangeFold.mem_bounds.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left hm]
      simp only [bind, EStateM.bind, ok start hend, List.range'_succ, List.foldl_cons,
        List.replicate_succ]
      exact ih (start + 1) (by omega) (step start b) (bumpState site t) (by simp [RangeFold.bounds])
  exact aux n 0 (by omega) init s (by simp [RangeFold.bounds])

end IsaWitness.Std.Forms.Sve.Whilelo
end
