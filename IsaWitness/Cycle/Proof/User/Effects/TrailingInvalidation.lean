/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.Tlb

@[expose] public section
namespace IsaWitness.Std.Tlb
set_option autoImplicit false

/-- The same TLBI operation (everything but the issue and completion times). -/
def TlbiEvent.sameOp (a b : TlbiEvent) : Prop :=
  a.issuer = b.issuer ∧ a.innerShareable = b.innerShareable ∧ a.lastLevelOnly = b.lastLevelOnly ∧
  a.ttl = b.ttl ∧
  a.asid = b.asid ∧ a.vmid = b.vmid ∧ a.vaStart = b.vaStart ∧ a.vaLen = b.vaLen

/-- **Trailing-TLBI erratum model.** -/
def trailingTlbiModel (base : InvalidationModel) (trails : TlbiEvent → TlbiEvent → Prop) :
    InvalidationModel where
  covers := base.covers
  completedBetween H pe ev t n :=
    base.completedBetween H pe ev t n ∧
    ∃ ev2 ∈ H.tlbiEvents, trails ev ev2 ∧ (∃ c, ev.dsbCompleteTime = some c ∧ c ≤ ev2.issueTime) ∧
      base.completedBetween H pe ev2 t n

/-- The same operation repeated. -/
def repeatTlbiModel (base : InvalidationModel) : InvalidationModel :=
  trailingTlbiModel base (fun ev ev2 => ev2.sameOp ev)

/-- Any inner-shareable TLBI by the same issuer. -/
def broadcastTrailer (ev ev2 : TlbiEvent) : Prop :=
  ev2.issuer = ev.issuer ∧ ev2.innerShareable = true

end IsaWitness.Std.Tlb
