module
public import IsaWitness.Std.Cycle.Proof.S3PartSeeRetryV2
import all IsaWitness.Std.Cycle.Proof.S3PartSeeRetryV2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Release
set_option autoImplicit false

/-- Specialize the inventory's retry coverage to each fetched word, after its descriptor update.
No retry form is required when the second classification has no target. -/
public theorem witnessedRetry_of_inventory {inv : InventoryWitnesses}
    (retryWitnessed : ∀ (w : BitVec 32) (f0 f : Form), classifyForm w = some f0 →
      classifyFormAbove f0.seeIndex w = some f → (inv f).isSome)
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : WitnessedRetry inv s c acc :=
  fun alt _ pa _ _ _ _ => retryWitnessed (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa)

end IsaWitness.Std.Release

