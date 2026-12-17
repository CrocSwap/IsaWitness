/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.Heap
/-!
# `CalleeSummary.Rep.MemoryFrame`

Ported from lean-runtime cfc6ef4c `Representation/MemoryFrame.lean` (D2309).
-/
@[expose] public section

namespace IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export
set_option autoImplicit true
universe u




/-- Bytes may change only inside the named write footprint. -/
def MemoryFrame (regions : List Region) (before after : Mach) : Prop :=
  ∀ address, (∀ region, region ∈ regions → ¬InRegion region.base region.bytes address) →
    after.mem address = before.mem address

namespace MemoryFrame

theorem read_frame (regions : List Region) (before after : Mach)
    (frame : MemoryFrame regions before after) (address : BitVec 64) (size : Nat)
    (bounds : address.toNat + size ≤ 2^64)
    (apart : ∀ region, region ∈ regions → (Region.mk address size).Disjoint region) :
    readLE after.mem address size = readLE before.mem address size := by
  apply readLE_congr
  intro j hj
  have addr := toNat_add_ofNat (a := address) (j := j) (by omega)
  apply frame
  intro region member inside
  have disjoint := apart region member
  unfold Region.Disjoint at disjoint
  unfold InRegion at inside
  simp only at disjoint
  rw [addr] at inside
  omega

end MemoryFrame

end IsaWitness.Release.TwoRun.CalleeSummary.Rep
