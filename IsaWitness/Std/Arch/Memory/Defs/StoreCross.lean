module
public import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Model.Run

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.StoreCross` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.StoreCross`). -/

@[expose] public section

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option maxHeartbeats 400000

/-- The first `k` steps of a plan fold: leaf update `(P i).2`, then byte `B i` at `(P i).1`. -/
noncomputable def pf (ee : Bool) (P : Nat → Nat × Option LeafUpdate) (B : Nat → BitVec 8) (M0 : Std.ExtHashMap Nat (BitVec 8))
    (k : Nat) : Std.ExtHashMap Nat (BitVec 8) :=
  (List.range k).foldl (fun m i => (applyUpdate ee m (P i).2).insert (P i).1 (B i)) M0

/-- The leaf updates of the first `k` plan entries. -/
def pus (P : Nat → Nat × Option LeafUpdate) (k : Nat) : List LeafUpdate :=
  (List.range k).filterMap fun i => (P i).2

end IsaWitness.Std.Mem.Store
