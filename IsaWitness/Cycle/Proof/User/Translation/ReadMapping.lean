/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView ArmFull
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

/-- Read aliases include arbitrary VAs outside the write set, ignoring the tag byte. -/
def ReadPAInjOn (s : State) (P : BitVec 64 → Prop) : Prop :=
  ∀ x, P x → ∀ y pa, Translate.el0ReadPA? s x = some pa →
    Translate.el0ReadPA? s y = some pa →
    y.toNat % 2 ^ 56 = x.toNat % 2 ^ 56

def ReadDescDisjoint (s : State) : Prop :=
  ∀ (x y : BitVec 64) (c : Cfg) (pa : Nat), cfgAt s y = some c →
    Translate.el0ReadPA? s x = some pa →
    ∀ a ∈ (translate c (memOf s) ⟨false, true, false, true⟩ y).reads, ∀ i < 8, pa ≠ a + i

end IsaWitness.Cycle.Proof.User.Translation
