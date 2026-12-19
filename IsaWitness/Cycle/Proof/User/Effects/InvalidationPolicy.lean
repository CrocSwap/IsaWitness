/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.Tlb

@[expose] public section
namespace IsaWitness.Std.Tlb
set_option autoImplicit false

/-- Whether a TLBI's ASID scope covers a record tag. -/
def asidCovers (ev : TlbiEvent) (tag : TlbTag) : Prop :=
  match ev.asid, ev.vaStart with
  | none, _ => True
  | some a, none => tag.nG = true ∧ tag.asid = a
  | some a, some _ => tag.nG = false ∨ tag.asid = a

/-- Whether a TLBI's VA scope overlaps a record's span. -/
def vaCovers (ev : TlbiEvent) (r : TlbWalkRecord) : Prop :=
  match ev.vaStart with
  | none => True
  | some s => s.toNat < r.spanBase.toNat + r.spanSize ∧ r.spanBase.toNat < s.toNat + ev.vaLen

/-- **Architectural invalidation model** (no errata). -/
def armArchInv : InvalidationModel where
  covers ev r lvl :=
    ev.vmid = r.tag.vmid ∧
    (ev.lastLevelOnly = true → ∃ leaf, r.leafRead? = some leaf ∧ leaf.level = lvl) ∧
    asidCovers ev r.tag ∧ vaCovers ev r ∧
    (∀ l, ev.ttl = some l → ∃ leaf, r.leafRead? = some leaf ∧ leaf.level = l ∧ lvl = l)
  completedBetween _ targetPe ev t n :=
    (ev.innerShareable = true ∨ ev.issuer = targetPe) ∧
    t ≤ ev.issueTime ∧ ∃ c, ev.dsbCompleteTime = some c ∧ ev.issueTime < c ∧ c ≤ n

end IsaWitness.Std.Tlb
