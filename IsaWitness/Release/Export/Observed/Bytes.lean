/- SPDX-License-Identifier: Apache-2.0 -/
module
namespace IsaWitness.Release.Observed.Bytes
set_option autoImplicit false
@[expose] public noncomputable section
abbrev Addr := BitVec 64
abbrev Image := Addr → BitVec 8

/-- Locations are physical byte identities after resolving aliases.
    The caller supplies actual membership and all concurrent faults. -/
def frame (active barred : Addr → Prop) (before after : Image) : Prop :=
  ∀ q, (¬ active q ∨ barred q) → after q = before q

/-- No selection order. Translation, event eligibility and address aliases
    are external facts. ST1B active lanes have width one byte. -/
def sve (ids : List Nat) (addr : Int → Addr) (pa : Addr → Addr) (bad : Addr → Prop)
    (before after : Image) : Prop :=
  frame (fun q => ∃ j ∈ ids, pa (addr j) = q) bad before after

/-- For ordinary stores the unit is a single-copy atomic access. A write
    must be from an eligible multi-access operation and must itself be
    free of exceptions/debug events. This is a projection on data bytes. -/
def ordinary (writes : List (Bool × Addr)) (multi : Prop) (pa : Addr → Addr)
    (except : Addr → Prop) (before after : Image) : Prop :=
  frame (fun q => multi ∧ ∃ va, (true,va) ∈ writes ∧ pa va = q) except before after

def choose (active barred : Addr → Prop) (before proposal : Image) : Image := by
  classical
  exact fun q => if active q ∧ ¬ barred q then proposal q else before q

end
end IsaWitness.Release.Observed.Bytes
