/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Whilelo.Loop
import all IsaWitness.Std.Forms.Sve.Whilelo.Loop
public import IsaWitness.Std.Forms.Sve.Whilelo.Bumps
import IsaWitness.Std.Forms.Sve.Fill.Run
import all IsaWitness.Std.Kit.RangeFold.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw
import IsaWitness.Std.Model.EndOfDecode

public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

theorem loop_run {n r : Nat} (lanes size : Nat) (lhs rhs : BitVec r) (init : BitVec n)
    (s : State) (bound : lanes * size ≤ n) :
    modelLoop lanes size lhs rhs init s =
      .ok ((List.range' 0 lanes).foldl (fun b i => step size rhs i b) (true, lhs, init))
        (BtiStep.bumpsState (List.replicate lanes 5233) s) := by
  unfold modelLoop
  simp only [bind, EStateM.bind]
  erw [runBumps lanes 5233 _ (step size rhs)]
  · rfl
  intro i hi b t
  obtain ⟨last, a, bits⟩ := b
  obtain ⟨_, hd⟩ := undef_pure .bool trivial (nextLabel 5233 t) (bumpState 5233 t)
  simp only [Undef.run] at hd
  have lim := Nat.le_trans (Nat.mul_le_mul_right size hi) bound
  simp only [bind, EStateM.bind, occLabel_run, hd, asl_Int, ite_true,
    pure, EStateM.pure, Fill.put_run i _ bits _ lim]
  rfl

end IsaWitness.Std.Forms.Sve.Whilelo
end
