/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Decode.Interface.SimdRouting
public import IsaWitness.ModelIface.Decode.Interface.LdstRouting.Defs

@[expose] public section

/-! Signature for the reusable LOAD/STORE segments (D542/D915: data moved to non-[F]
`Decode.Internal.LdstSegments`, instance provided by `Decode.Export`). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
    IsaWitness.ModelIface.Decode.LdstRouting
set_option autoImplicit false

namespace IsaWitness.ModelIface.Decode.LdstSegments

class LdstSegmentsData where
  catalog : List (List Route)
  blocks : Int → BitVec 32 → List (List Arm)
  blocks_routes : ∀ (pc : Int) (word : BitVec 32),
    (blocks pc word).map (List.map Arm.route) = catalog

def catalog [d : LdstSegmentsData] : List (List Route) := d.catalog

noncomputable def blocks [d : LdstSegmentsData] (pc : Int) (word : BitVec 32) : List (List Arm) :=
  d.blocks pc word

end IsaWitness.ModelIface.Decode.LdstSegments
