/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CallLogs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
theorem byteWrites_succ {m : Nat} (va : BitVec 64) (v : BitVec m) (k : Nat) :
    byteWrites va v (k + 1) = byteWrites va v k ++ [(va + BitVec.ofNat 64 k, v.extractLsb' (8 * k)
      8)] := by
  simp [byteWrites, List.range_succ]
theorem byteWrites_prefix {m : Nat} (va : BitVec 64) (v : BitVec m) {k n : Nat}
    (h : k ≤ n) : byteWrites va v k <+: byteWrites va v n := by
  induction h with
  | refl => exact ⟨[], List.append_nil _⟩
  | step _ ih =>
    obtain ⟨xs, hx⟩ := ih
    rw [byteWrites_succ, ← hx]
    exact ⟨_, (List.append_assoc _ _ _).symm⟩

end IsaWitness.Std.Leak
