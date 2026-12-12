module
public import IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
public import IsaWitness.Std.Cycle.Proof.S3WithWriteV2
public import IsaWitness.Std.Cycle.Proof.S3W11EncQ
public import IsaWitness.Std.Cycle.Proof.S3CensusDefectScope

/-! # D363 + B3 definitions (definitions only, H6): the census condition of the land chain on the V2 write gap.

`CensusEncQV2` is `CensusEncQ` with lane-a2's `WithWriteV2 @PartTakenQ` (the ordinary-write clause replaced by
`WriteArgsV2`) in place of `PartTakenQ`. Agreed with modsys (census_enc_v2) 05:42Z.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The land census condition on the V2 write gap. -/
@[expose] def CensusEncQV2 {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop :=
  (NoDefectQ u c → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c) ∧ EncQ u c

end

end IsaWitness.Std.Cycle.Proof
