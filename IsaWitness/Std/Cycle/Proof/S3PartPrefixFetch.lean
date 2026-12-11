/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PartStmts
import all IsaWitness.Std.Cycle.Proof.S3PartStmts
import IsaWitness.Std.Cycle.Proof.S3Prefix
import IsaWitness.Std.Cycle.Proof.S3Fetch

/-!
# S3 parts (a2) and (b): `PartPrefix` and `PartFetch` (decision 220)

Both parts follow from the existing conditional theorems `partPrefix_of_btt` (S3Prefix) and `partFetch_core`
(S3Fetch), whose extra hypotheses are fields of `S3Hyp`: `hnoReset` (BttNotReset), `noResidual`, `hnoIllegal`,
`syncCfg`, `nonSecure`. Non-vacuity: `S3Hyp` holds at the GB10 mapped state (`GB10.s3Hyp_sat_mapped`, CycleScopeSat).
-/

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- **S3 part (a2), `PartPrefix`**: from `S3Hyp`, the RESET check, the user prefix and the fetch address run cleanly. -/
public theorem s3_partPrefix : PartPrefix := by
  unfold PartPrefix
  intro inv s c acc H req s0 s1 hd hp
  exact partPrefix_of_btt inv s c acc H.toS3HypBase H.hnoReset req s0 s1 hd hp

/-- **S3 part (b), `PartFetch`**: from `S3Hyp`, the fetch either returns an A64 word through a mapped alternative or
takes an instruction abort / alignment fault ending in a synchronous exception entry. -/
public theorem s3_partFetch : PartFetch := by
  unfold PartFetch
  intro inv s c acc H s4 drawn hreach
  exact partFetch_core inv s c acc H.toS3HypBase H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
    s4 drawn hreach

end IsaWitness.Std.Cycle.Proof
