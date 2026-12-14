/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.CallDispatch

public section
/-! [X] (D971, l4-fidelity) Proves `S3V2Top.Leaves.call_runOK2_of_gaps_writeV2` from
`S3V2CallDispatch.CallSubDispatchers`. -/
set_option autoImplicit false

namespace IsaWitness.Export.S3CallDispatch
open IsaWitness.Std.Cycle.Proof

theorem call_runOK2_of_gaps_writeV2 (hSub : S3V2CallDispatch.CallSubDispatchers) :
    S3V2F.call_runOK2_of_gaps_writeV2 :=
  S3V2CallDispatch.call_runOK2_of_gaps_writeV2 hSub

end IsaWitness.Export.S3CallDispatch
