/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate

@[expose] public noncomputable section

/-! # L6 Lane L3B (`M7`): `CacheWalkUpdate` — exact memory update of cache walk (Row 182) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Cycle.Proof.L6.L3B
set_option autoImplicit false

/-- Extract the exact memory change of `AArch64_TranslateAddress` under `DcScope` into at most
one optional `LeafUpdate` (`applyUpdate c.ee s.mem up`) backed by `DcEvidence`. -/
theorem cache_walk_update [hDc : IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
    {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : DcScope s va acc c) (size : Int) :
    ∃ ad u, AArch64_TranslateAddress va acc true size s = .ok ad u ∧
      ∃ o up, Agrees s va acc c o ad ∧ u.regs = s.regs ∧
        u.mem = applyUpdate c.ee s.mem up ∧ u.tags = s.tags ∧
        (∀ lu, up = some lu →
          ∃ a alt, alt ∈ (translate c (memOf s) a va).alts ∧ alt.update = some lu) := by
  obtain ⟨ad, u, htr, o, up, hAg, hregs, hmem, htags, hEv, _⟩ :=
    hDc.translateAddress_cache scope size
  exact ⟨ad, u, htr, o, up, hAg, hregs, hmem, htags, hEv.1⟩

end IsaWitness.Cycle.Proof.L6.L3B
