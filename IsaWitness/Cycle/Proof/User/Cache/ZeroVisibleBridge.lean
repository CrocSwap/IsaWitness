/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.ZeroInterval
public import IsaWitness.Cycle.Proof.User.Effects.ZeroWalkKept
public import IsaWitness.Cycle.Proof.User.Effects.ZeroVisibleImage
public import IsaWitness.Cycle.Proof.User.Cache.ZeroPrefixImageV3

@[expose] public noncomputable section

/-! # User Lane L3B (`M7 DcZvaV3`): `ZeroVisibleBridge` — link L2 visible/walk to L3B prefix -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Cycle.Proof.User.Effects

namespace IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

/-- Any byte outside `[base, base + n)` under `ZeroImage base n s t` has unchanged memory. -/
theorem zeroImage_outside_mem {s t : State} {base : BitVec 56} {n : Nat}
    (h : ZeroImage base n s t) (bound : base.toNat + n ≤ 2 ^ 56) {p : Nat}
    (hout : ¬ (base.toNat ≤ p ∧ p < base.toNat + n)) :
    t.mem[p]? = s.mem[p]? := by
  have hi := ZeroImage.interval h bound p
  simpa [hout] using hi

/-- Any byte inside `[base, base + n)` under `ZeroImage base n s t` is zeroed to `some 0#8`. -/
theorem zeroImage_inside_mem {s t : State} {base : BitVec 56} {n : Nat}
    (h : ZeroImage base n s t) (bound : base.toNat + n ≤ 2 ^ 56) {p : Nat}
    (hin : base.toNat ≤ p ∧ p < base.toNat + n) :
    t.mem[p]? = some 0#8 := by
  have hi := ZeroImage.interval h bound p
  simpa [hin] using hi

/-- Combining `WalkBytesKept.of_zero` and `CodeBytesKept.of_zero` from `ZeroImage`. -/
theorem zeroImage_walk_and_code_kept {s t : State} {base : BitVec 56} {n : Nat}
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (h : ZeroImage base n s t)
    (hw : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads,
      ∀ i < 8, ∀ j < n, a + i ≠ (base + BitVec.ofNat 56 j).toNat)
    (hc : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ i < 4, ∀ j < n, pa + i ≠ (base + BitVec.ofNat 56 j).toNat) :
    WalkBytesKept s t va acc c ∧ CodeBytesKept s t c acc :=
  ⟨WalkBytesKept.of_zero h hw, CodeBytesKept.of_zero h hc⟩

end IsaWitness.Cycle.Proof.User.Cache
