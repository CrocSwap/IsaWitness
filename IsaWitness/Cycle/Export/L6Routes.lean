/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6Routes
public import IsaWitness.Cycle.Proof.L6.L2.Tlb
public import IsaWitness.Cycle.Proof.L6.L2.TlbiDecode
public import IsaWitness.Cycle.Proof.L6.L2.TlbErrata
public import IsaWitness.Cycle.Proof.L6.L2.ErrorQuiet
public import IsaWitness.Cycle.Proof.L6.L2.ReturnsOfNil
public import IsaWitness.Cycle.Proof.L6.L2.ErrorOrder
public import IsaWitness.Cycle.Proof.L6.L2.RetryNoDataV3
public import IsaWitness.Cycle.Proof.S3V2.ReachExec
public import IsaWitness.Cycle.Proof.S3V2.SeeRetry

/-!
# [X] L6 Lane L2 routes, S3Ready/SeeRetry, and SysCache exports (D1043, M9+M10+M11)

Exports:
- M9 `ErrorOrder` (`Prog.Returns`, `Prog.ErrorQuiet`, `prog_errorQuiet_args`,
  `Prog.returns_of_nil`, `see_disjoint_projection`, `ErrorOrder.quiet`)
- M10 `S3V2` ready/retry re-exports (`memPremises_reachExec`, `s3_partReadyExec`,
  `reachExec_execInv`, `s3_partSeeRetryV2_proved`)
- M11 `SysCache` (`Tlb`, `TlbiDecode`, `TlbErrata`)
-/

namespace IsaWitness.Cycle.Export.L6Routes
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L2 (
  Prog.Returns
  Prog.ErrorQuiet
  prog_errorQuiet_args
  Prog.returns_of_nil
  see_disjoint_projection
  ErrorOrder.quiet
  seeRaised_events
)
export IsaWitness.Std.Cycle.Proof.S3V2 (
  memPremises_reachExec
  s3_partReadyExec
  reachExec_execInv
)
export IsaWitness.Cycle.Proof.S3V2.SeeRetry (
  s3_partSeeRetryV2_proved
)
end

end IsaWitness.Cycle.Export.L6Routes
