/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryMsrFH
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

/-- `case_MsrImmediate` at `op2 = 2`. -/
theorem case_MsrImmediate_op2_2 (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {sX : State} {w : BitVec 32} (C : RetryCtx real inv sX 703 w Forms.System.MsrImmediate.form)
    {c0 : Case (Forms.System.MsrImmediate.fullWitness).spec.Fields}
    (hc0 : c0 ∈ (Forms.System.MsrImmediate.fullWitness).spec.cases)
    (x : (Forms.System.MsrImmediate.fullWitness).spec.Fields)
    (hw : (Forms.System.MsrImmediate.fullWitness).spec.encode x = w) {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) (hk : x.val.op2 = 2#3) : RetryOutcome real inv w s1 := by
  obtain ⟨⟨next, hG⟩, ks, rfl⟩ := S3SeeRaiseShape.raise_MsrImmediate C.prim c0 hc0 real x sX s1 e hDS hrun hsee
  obtain ⟨hS, hHalt, hE, hM, -⟩ := retry_state 703 ks C.ready C.exec C.mem
  obtain ⟨hop1, hop2⟩ := routing hG
  obtain ⟨⟨op1, crm, op2⟩, hx⟩ := x
  have hw' : Forms.System.MsrImmediate.Raw.encode ⟨op1, crm, op2⟩ = w := hw
  subst hw'
  simp only at hop1 hop2 hk
  subst hop1
  subst hk
  rcases bv4_cases crm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
    | exact absurd (by decide) hx.1
    | exact absurd (by decide) hx.2
    | exact armA_cert real C ks 1030 (M := 0xFFFFFFFF#32) (V := 0xD500403F#32) (by decide) (by decide +kernel)
        (by decide)
    | exact Or.inr (Or.inl (armB real (above_none_of_word (by decide +kernel)) hS hHalt hE hM
        (Decode.retry_msr_unalloc _ _ _ _ (by decide) (by decide) hS)))

end

end IsaWitness.Std.Cycle.Proof.SeeRetryMsrF
