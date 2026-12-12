module
public import IsaWitness.Std.Cycle.Proof.S3CensusSlowV2
import IsaWitness.Std.Cycle.Proof.S3CensusPairStlxr
import IsaWitness.Std.Cycle.Proof.S3CensusPairLdp
import IsaWitness.Std.Cycle.Proof.S3CensusPairLdpswPost
import IsaWitness.Std.Cycle.Proof.S3CensusPairStnp
import IsaWitness.Std.Cycle.Proof.S3CensusPairStpOffset
import IsaWitness.Std.Cycle.Proof.S3CensusPairStpPost
import IsaWitness.Std.Cycle.Proof.S3CensusPairStpPre
import IsaWitness.Std.Cycle.Proof.S3CensusLdra
import IsaWitness.Std.Cycle.Proof.S3CensusExclPair
import IsaWitness.Std.Cycle.Proof.S3StlurV2

/-! # LAND-CLOSE: the V2 census residual is discharged

Every field of `CensusSlowV2` is a proved theorem:
- lane-c: `S3CensusPair.qx_*` (STLXR, LDP offset, LDPSW post, STNP, STP offset/post/pre)
- ct-1: `S3CensusLdra.qx_LoadStore_Ldra` and `S3CensusExclPair.qx_LoadStore_Exclusive_{LDXP,LDAXP}`
- lane-a2: `qx_SimdFpOrdered_StlurV2`, at the revised write clause -/

namespace IsaWitness.Std.Cycle.Proof.S3CensusSlowV2

public section

/-- **`CensusSlowV2` holds.** -/
theorem censusSlowV2_proved : CensusSlowV2 where
  q_LoadStore_Exclusive_LDAXP := S3CensusExclPair.qx_LoadStore_Exclusive_LDAXP
  q_LoadStore_Exclusive_LDXP := S3CensusExclPair.qx_LoadStore_Exclusive_LDXP
  q_LoadStore_Exclusive_STLXR := S3CensusPair.qx_LoadStore_Exclusive_STLXR
  q_LoadStore_LdpOffset := S3CensusPair.qx_LoadStore_LdpOffset
  q_LoadStore_LdpswPost := S3CensusPair.qx_LoadStore_LdpswPost
  q_LoadStore_Ldra := S3CensusLdra.qx_LoadStore_Ldra
  q_LoadStore_Stnp := S3CensusPair.qx_LoadStore_Stnp
  q_LoadStore_StpOffset := S3CensusPair.qx_LoadStore_StpOffset
  q_LoadStore_StpPost := S3CensusPair.qx_LoadStore_StpPost
  q_LoadStore_StpPre := S3CensusPair.qx_LoadStore_StpPre
  q_SimdFpOrdered_StlurV2 := qx_SimdFpOrdered_StlurV2

end

#print axioms censusSlowV2_proved

end IsaWitness.Std.Cycle.Proof.S3CensusSlowV2
