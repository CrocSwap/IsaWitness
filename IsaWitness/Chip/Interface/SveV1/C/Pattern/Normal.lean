/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SveV1.C

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1.Pattern
open IsaWitness.ModelIface.Model

def Normal (k : DeltaKey) (w : BitVec 32) (s t : Regs) : Prop :=
  (k = .whilelo ∨ t.PSTATE = s.PSTATE) ∧
  (∀ i : Fin 31, t.gpr[i.val] ≠ s.gpr[i.val] → k = .cntb ∧ i.val = (w.extractLsb' 0 5).toNat) ∧
  (∀ i : Fin 16, t._P[i] ≠ s._P[i] →
    (k = .whilelo ∨ k = .ptrue) ∧ i.val = (w.extractLsb' 0 4).toNat) ∧
  (∀ i : Fin 32, t._Z[i] ≠ s._Z[i] →
    (k = .dup ∨ k = .ld1bBr ∨ k = .ld1bBi) ∧ i.val = (w.extractLsb' 0 5).toNat)

end IsaWitness.Std.SveV1.Pattern
