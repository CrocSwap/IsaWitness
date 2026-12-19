/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.S3DcTranslate
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle

@[expose] public noncomputable section

/-! # User Lane L3B (`M7`): `CacheWalkUpdate` — cache walk update (Row 182) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

/-- **D1167 `CacheWalkUpdate` (Row 182)**: extract the exact memory change of
`AArch64_TranslateAddress` under `DcScope` into at most one optional `LeafUpdate`
(`applyUpdate c.ee s.mem up`) whose updated address lies in the logged abstract walk reads. -/
theorem cache_walk_update
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : DcScope s va acc c) (size : Int) :
    ∃ ad u, AArch64_TranslateAddress va acc true size s = .ok ad u ∧
      ∃ o up, Agrees s va acc c o ad ∧ u.regs = s.regs ∧
        u.mem = applyUpdate c.ee s.mem up ∧ u.tags = s.tags ∧
        (∀ lu, up = some lu →
          ∃ a alt, alt ∈ (translate c (memOf s) a va).alts ∧ alt.update = some lu ∧
            lu.addr ∈ (translate c (memOf s) a va).reads) := by
  obtain ⟨ad, u, htr, o, up, hAg, hregs, hmem, htags, hEv, _⟩ :=
    hDc.translateAddress_cache scope size
  refine ⟨ad, u, htr, o, up, hAg, hregs, hmem, htags, ?_⟩
  intro lu hlu
  obtain ⟨a, alt, halt, hupd⟩ := hEv.1 lu hlu
  exact ⟨a, alt, halt, hupd, (hAS.walkUpdateIsFlags c (memOf s) a va alt lu halt hupd).2.1⟩

end IsaWitness.Cycle.Proof.User.Cache
