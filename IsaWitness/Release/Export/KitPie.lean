/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitPieDefs
public import IsaWitness.Release.Export.KitL1Adrp
/-!
# IsaWitness.Release.Export.KitPie

Base-parametric callee summaries (D2440): a position-independent executable is PIE (`ET_DYN`), so its
code and data sit at `b + a` for a link address `a` and a load base `b`; a summary is stated for
every load base `b` that is 4 KiB-aligned (`Aligned b`) and keeps the image in the EL0 low half
(`LowImage b hi`: `b + hi ≤ 2 ^ 55` for the image's highest link address `hi`). The link-address
form is the `b := 0` instance (`atB_zero`). This kit holds the arithmetic every callee needs:
* `atB b a := b + a`; `atB_zero`;
* `atB_toNat`: `(b + a).toNat = b.toNat + a.toNat` in the low half; `atB_low` (below `2 ^ 55`),
  `atB_bit55` (bit 55 clear: a low EL0 VA);
* `atB_ofNat_toNat`: `(b + a + i).toNat = b.toNat + a.toNat + i` for code offsets `i`;
* `atB_sub` / `atB_rel`: PC differences and PC-relative targets do not depend on `b`;
* `RegionB b R`: the PCs `b + y` for link PCs `y ∈ R`; `regionB_zero`, `regionB_atB`;
* `pageOf_atB`: the page of `b + a` is `b + pageOf a` (`ADRP` over the base; `KitL1.pageOf_add`).
-/
@[expose] public section
open IsaWitness.Release.Export.KitL1
namespace IsaWitness.Release.Export.KitPie
set_option autoImplicit false

/-- `ADRP` over the base: the page of `b + a` is `b + pageOf a` for an aligned `b`. -/
theorem pageOf_atB {b : BitVec 64} (hb : Aligned b) (a : BitVec 64) :
    IsaWitness.Release.Export.KitL1.pageOf (atB b a) = atB b (IsaWitness.Release.Export.KitL1.pageOf a) :=
  IsaWitness.Release.Export.KitL1.pageOf_add b a hb

end IsaWitness.Release.Export.KitPie
