/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L2.ZeroPhysicalImage
public import IsaWitness.Cycle.Interface.L6Premises

/-!
# L6 Lane L2 (M6 V3ZeroData): `ZeroWalkKept` (D1043, v10 `Release.Premises.ZeroWalkKept`)

`ZeroImage` preserves descriptor walk bytes (`WalkBytesKept`) and fetched code bytes
(`CodeBytesKept`) whenever the zeroed block is disjoint from those bytes.
-/

@[expose] public noncomputable section

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate

namespace IsaWitness.Cycle.Proof.L6.L2
set_option autoImplicit false

/-- Descriptor bytes read by the translation walk of `va` are unchanged from `s` to `t`. -/
def WalkBytesKept (s t : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop :=
  ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads,
    ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i)

/-- Instruction word bytes for every ok translation alternative of `PC` are unchanged. -/
def CodeBytesKept (s t : State) (c : Cfg) (acc : AccessDescriptor) : Prop :=
  ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
    ∀ pa a g p, alt.outcome = .ok pa a g p →
      ∀ i < 4, t.mem.get? (pa + i) = s.mem.get? (pa + i)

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

end IsaWitness.Cycle.Proof.L6.L2
