/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryMsrF0
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryMsrF1
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryMsrF2
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryCertF
public import IsaWitness.Std.Cycle.Proof.S3SeeRaiseShape
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetryProofs
import all IsaWitness.Std.Forms.System.ImmediateComplete

/-!
# SEE retry of `MSR (immediate)` (decisions 234, 236)

`MSR (immediate)` raises `Error_See` when `op1 = 0` and `op2 ∈ {0, 1, 2}` (`routingError`). The form's fields already
exclude the `CFINV` and `AXFLAG` words. Of the rest:
- `CRm = 0, op2 = 1` (`0xD500403F`) re-decodes to `XAFLAG` (SEE 1030): arm (a);
- the 45 words with `CRm ≠ 0` have no decode clause above SEE 703, and the retried decode is the group's final clause
  (`SeeRetryProofs.retry_msr_unalloc`): arm (b).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.SeeRetryArms IsaWitness.Std.Cycle.Proof.SeeAboveCert
open IsaWitness.Std.Cycle.Proof.SeeRetryCertF

namespace IsaWitness.Std.Cycle.Proof.SeeRetryMsrF
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

/-- `MSR (immediate)`: arm (a) for `XAFLAG`, arm (b) otherwise. -/
theorem case_MsrImmediate (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {sX : State} {w : BitVec 32} (C : RetryCtx real inv sX 703 w Forms.System.MsrImmediate.form)
    {c0 : Case (Forms.System.MsrImmediate.fullWitness).spec.Fields}
    (hc0 : c0 ∈ (Forms.System.MsrImmediate.fullWitness).spec.cases)
    (x : (Forms.System.MsrImmediate.fullWitness).spec.Fields)
    (hw : (Forms.System.MsrImmediate.fullWitness).spec.encode x = w) {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : RetryOutcome real inv w s1 := by
  obtain ⟨⟨next, hG⟩, -⟩ := S3SeeRaiseShape.raise_MsrImmediate C.prim c0 hc0 real x sX s1 e hDS hrun hsee
  rcases (routing hG).2 with h | h | h
  · exact case_MsrImmediate_op2_0 real C hc0 x hw hDS hrun hsee h
  · exact case_MsrImmediate_op2_1 real C hc0 x hw hDS hrun hsee h
  · exact case_MsrImmediate_op2_2 real C hc0 x hw hDS hrun hsee h

end

end IsaWitness.Std.Cycle.Proof.SeeRetryMsrF
