/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.WalkByteCondition
public import IsaWitness.Cycle.Proof.User.Effects.CodeByteCondition
public import IsaWitness.Cycle.Proof.User.Effects.ZeroPhysicalImage
public import IsaWitness.Cycle.Interface.StateFacts

/-!
# User Lane L2 (M6 V3ZeroData): `ZeroWalkKept` (D1043, v10 `Release.Premises.ZeroWalkKept`)

`ZeroImage` preserves descriptor walk bytes (`WalkBytesKept`) and fetched code bytes
(`CodeBytesKept`) whenever the zeroed block is disjoint from those bytes.
-/

@[expose] public noncomputable section

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate

namespace IsaWitness.Cycle.Proof.User.Effects
set_option autoImplicit false

theorem WalkBytesKept.of_zero {s t : State} {base : BitVec 56} {n : Nat} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (z : ZeroImage base n s t)
    (desc : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads,
      ∀ i < 8, ∀ j < n, a + i ≠ (base + BitVec.ofNat 56 j).toNat) :
    WalkBytesKept s t va acc c := by
  intro a ha i hi
  simp only [Std.ExtHashMap.get?_eq_getElem?]
  exact z.2.1 _ (desc a ha i hi)

theorem CodeBytesKept.of_zero {s t : State} {base : BitVec 56} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (z : ZeroImage base n s t)
    (code : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ i < 4, ∀ j < n, pa + i ≠ (base + BitVec.ofNat 56 j).toNat) :
    CodeBytesKept s t c acc := by
  intro alt ha pa a g p ok i hi
  simp only [Std.ExtHashMap.get?_eq_getElem?]
  exact z.2.1 _ (code alt ha pa a g p ok i hi)

end IsaWitness.Cycle.Proof.User.Effects
