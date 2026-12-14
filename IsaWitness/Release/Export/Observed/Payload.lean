/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.Bytes
public import IsaWitness.Arch.Interface.UserView
open IsaWitness.Std
namespace IsaWitness.Release.Observed.Bytes
set_option autoImplicit false
@[expose] public noncomputable section

/-- Physical data bytes. Exclude descriptor and tag updates in domain.
    Resolve aliases and supply the full fault and debug set externally. -/
structure Mapping where
  pa : Addr → Addr
  domain : Addr → Prop
  blocked : Addr → Prop
  multi : Prop

def memory (t : State) : Image := fun q => (t.mem.get? q.toNat).getD 0

def Mapping.deny (m : Mapping) (va : Addr) (q : Addr) : Prop :=
  q = m.pa va ∨ m.blocked q ∨ ¬m.domain q

/-- The actual observed image is supplied, never existentially chosen.
    Includes the fault at i even if the supplier missed it. -/
def storeAt (m : Mapping) (ids : List Nat) (addr : Int → Addr) (i : Nat)
    (t : State) (shown : Image) : Prop :=
  i ∈ ids ∧ sve ids addr m.pa (m.deny (addr i)) (memory t) shown

def cutAt (m : Mapping) (writes : List (Bool × Addr)) (n : Nat) (t : State)
    (shown : Image) : Prop :=
  ordinary writes m.multi m.pa (fun q => m.blocked q ∨ ¬m.domain q ∨
    ∃ wr va, writes[n]? = some (wr,va) ∧ m.pa va = q) (memory t) shown

/-- Data correctness relative to the pre-state. A model-relative byte
    variation alone does not prove this. -/
def dataFrame (m : Mapping) (active blocked : Addr → Prop) (s : State)
    (shown : Image) : Prop :=
  ∀ q, m.domain q → (¬ active q ∨ blocked q) → shown q = memory s q

/-- At the hardware boundary, both checks apply to the same supplied
    postimage. The pre-state check is independent of the replay check. -/
def storeRun (m : Mapping) (ids : List Nat) (addr : Int → Addr) (i : Nat)
    (s t : State) (shown : Image) : Prop :=
  storeAt m ids addr i t shown ∧
  dataFrame m (fun q => ∃ j ∈ ids, m.pa (addr j) = q) (m.deny (addr i)) s shown

def cutRun (m : Mapping) (ws : List (Bool × Addr)) (n : Nat)
    (s t : State) (shown : Image) : Prop :=
  n < ws.length ∧ cutAt m ws n t shown ∧
  dataFrame m (fun q => m.multi ∧ ∃ va, (true,va) ∈ ws ∧ m.pa va = q)
    (fun q => m.blocked q ∨ ∃ wr va, ws[n]? = some (wr,va) ∧ m.pa va = q) s shown

end
end IsaWitness.Release.Observed.Bytes
