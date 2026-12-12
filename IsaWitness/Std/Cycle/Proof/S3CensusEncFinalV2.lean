module
public import IsaWitness.Std.Cycle.Proof.S3CensusInventoryV2
public import IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree
public import IsaWitness.Std.Cycle.Proof.S3CensusSlowV2Proved
public import IsaWitness.Std.Cycle.Proof.S3PartTakenBoundEncClosed

/-! # LAND-CLOSE V2: the census inputs of the final bound, all proved

- `census_s3_v2_proved : GapCensus2V2` (`census_s3_v2` at `censusSlowV2_proved`)
- `census_enc_v2`: the V2 census conjoined with the field-range census (`encCensus_proved`). Its call condition is
  `CensusEncQV2 u c := (NoDefectQ u c → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c) ∧ EncQ u c`
  (burn-5 D363), written out here
- `drawsSafe_s3_free` (`S3DrawsInventoryFree`) -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof.S3PartTakenCensusV2
set_option autoImplicit false

public section

/-- The V2 census argument, with no residual. -/
theorem census_s3_v2_proved : GapCensus2V2 := census_s3_v2 S3CensusSlowV2.censusSlowV2_proved

/-- **The V2 census at `CensusEncQV2`**, with no residual: `census_s3_v2_proved` and `encCensus_proved`. -/
theorem census_enc_v2 :
    ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg) (acc : AccessDescriptor),
      S3Hyp inv s c acc → PartTakenInventoryCensus2
        (fun {α : Type} (u : State) (c : Call α) =>
          (NoDefectQ u c → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c) ∧ EncQ u c) inv :=
  fun inv s c acc H f w hw => by
    obtain ⟨a, b, d, e, g⟩ := census_s3_v2_proved inv s c acc H f w hw
    exact ⟨a, b, d, fun real _ _ cs hcs fields =>
      callArgs_and (e real cs hcs fields) (encCensus_proved inv s c acc H f w hw real cs hcs fields), g⟩

end

#print axioms census_s3_v2_proved
#print axioms census_enc_v2

end IsaWitness.Std.Cycle.Proof.S3PartTakenCensusV2
