/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Decode.Interface.SimdRouting

@[expose] public section

/-! Signature for the reusable SIMD segments (D542/D915: data moved to non-[F]
`Decode.Internal.SimdSegments`, instance provided by `Decode.Export`). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false

namespace IsaWitness.ModelIface.Decode.SimdSegments

class SimdSegmentsData where
  catalog : List (List Route)
  blocks : {real : Type} → [Sail.SailReal real] → Int → BitVec 32 → List (List Arm)
  blocks_routes : ∀ {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32),
    (blocks (real := real) pc word).map (List.map Arm.route) = catalog

def catalog [d : SimdSegmentsData] : List (List Route) := d.catalog

noncomputable def blocks [d : SimdSegmentsData] {real : Type} [Sail.SailReal real]
    (pc : Int) (word : BitVec 32) : List (List Arm) :=
  d.blocks (real := real) pc word

end IsaWitness.ModelIface.Decode.SimdSegments
