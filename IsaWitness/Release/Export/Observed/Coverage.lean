/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.Payload
open IsaWitness.Std
namespace IsaWitness.Release.Observed.Bytes
set_option autoImplicit false
@[expose] public noncomputable section

/-- A physical byte observation with explicit presence. The whole data
    domain must be fixed by the deployment. Each query must be covered.
    Neither unknown data nor an absent key can supply a zero receipt. -/
def present (m : Mapping) (s t : State) (seen : Addr → Option (BitVec 8)) (q : Addr) : Prop :=
  m.domain q ∧ ∀ a, m.domain a →
    (s.mem.get? a.toNat).isSome ∧ (t.mem.get? a.toNat).isSome ∧ (seen a).isSome

def decode (seen : Addr → Option (BitVec 8)) : Image := fun q => (seen q).getD 0

def observedStore (m : Mapping) (ids : List Nat) (addr : Int → Addr) (i : Nat)
    (s t : State) (seen : Addr → Option (BitVec 8)) (q : Addr) : Prop :=
  present m s t seen q ∧ storeRun m ids addr i s t (decode seen)

def observedCut (m : Mapping) (ws : List (Bool × Addr)) (i : Nat)
    (s t : State) (seen : Addr → Option (BitVec 8)) (q : Addr) : Prop :=
  present m s t seen q ∧ cutRun m ws i s t (decode seen)

end
end IsaWitness.Release.Observed.Bytes
