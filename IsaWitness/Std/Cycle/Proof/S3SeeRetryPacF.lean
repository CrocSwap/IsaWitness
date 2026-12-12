/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryCertF
public import IsaWitness.Std.Cycle.Proof.S3SeeRaiseShape
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryAut
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.System.PaciaHint.Defs
import all IsaWitness.Std.Forms.System.PacibHint.Defs
import all IsaWitness.Std.Forms.System.PacHint

/-!
# SEE retry of the PAC hint raisers (decisions 234, 236, 241)

- `PACIA (hint)` (SEE 712) and `PACIB (hint)` (SEE 714) raise `Error_See` only at their `select = none` word
  (`link = 0`, `second = 1`). `classifyForm` picks `HINT` for that word, not the raiser, so a fetched word
  classified to either raiser never raises: these cases are vacuous.
- `AUTIA (hint)` (SEE 63) and `AUTIB (hint)` (SEE 65) raise only at `0xD50321BF` / `0xD50321FF`. No decode clause
  lies above the raiser, and the retried decode is the unallocated hint: arm (c) (`SeeRetryAut.armC_autia`,
  `SeeRetryAut.armC_autib`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.SeeRetryArms IsaWitness.Std.Cycle.Proof.SeeAboveCert
open IsaWitness.Std.Cycle.Proof.SeeRetryCertF IsaWitness.Std.Cycle.Proof.SeeRetryAut

namespace IsaWitness.Std.Cycle.Proof.SeeRetryPacF
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := BitVec.eq_zero_or_eq_one x

public section

/-- `PACIA (hint)`: its only SEE word is classified as `HINT`, so the case is vacuous. -/
theorem case_PaciaHint (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {sX : State} {w : BitVec 32} (C : RetryCtx real inv sX 712 w Forms.System.PaciaHint.form)
    (hcl : classifyForm w = some Forms.System.PaciaHint.form)
    {c0 : Case (Forms.System.PaciaHint.witness).spec.Fields}
    (hc0 : c0 ∈ (Forms.System.PaciaHint.witness).spec.cases)
    (x : (Forms.System.PaciaHint.witness).spec.Fields)
    (hw : (Forms.System.PaciaHint.witness).spec.encode x = w) {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : RetryOutcome real inv w s1 := by
  obtain ⟨hsel, -⟩ := S3SeeRaiseShape.raise_PaciaHint C.prim c0 hc0 real x sX s1 e hDS hrun hsee
  exfalso
  obtain ⟨link, second⟩ := x
  have hw' : Forms.System.PaciaHint.encode ⟨link, second⟩ = w := hw
  subst hw'
  simp only at hsel
  rcases bv1_cases link with rfl | rfl <;> rcases bv1_cases second with rfl | rfl <;>
    first | exact absurd hsel (by decide) | exact absurd hcl (by rw [show classifyForm (Forms.System.PaciaHint.encode ⟨0#1, 1#1⟩) = some Forms.System.Hint.form from rfl]; intro h; injection h with h; cases h)

/-- `PACIB (hint)`: its only SEE word is classified as `HINT`, so the case is vacuous. -/
theorem case_PacibHint (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {sX : State} {w : BitVec 32} (C : RetryCtx real inv sX 714 w Forms.System.PacibHint.form)
    (hcl : classifyForm w = some Forms.System.PacibHint.form)
    {c0 : Case (Forms.System.PacibHint.witness).spec.Fields}
    (hc0 : c0 ∈ (Forms.System.PacibHint.witness).spec.cases)
    (x : (Forms.System.PacibHint.witness).spec.Fields)
    (hw : (Forms.System.PacibHint.witness).spec.encode x = w) {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : RetryOutcome real inv w s1 := by
  obtain ⟨hsel, -⟩ := S3SeeRaiseShape.raise_PacibHint C.prim c0 hc0 real x sX s1 e hDS hrun hsee
  exfalso
  obtain ⟨link, second⟩ := x
  have hw' : Forms.System.PacibHint.encode ⟨link, second⟩ = w := hw
  subst hw'
  simp only at hsel
  rcases bv1_cases link with rfl | rfl <;> rcases bv1_cases second with rfl | rfl <;>
    first | exact absurd hsel (by decide) | exact absurd hcl (by rw [show classifyForm (Forms.System.PacibHint.encode ⟨0#1, 1#1⟩) = some Forms.System.Hint.form from rfl]; intro h; injection h with h; cases h)

/-- `AUTIA (hint)`: arm (c) at `0xD50321BF`. -/
theorem case_Autia (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {sX : State} {w : BitVec 32} (C : RetryCtx real inv sX 63 w Forms.System.Autia.form)
    {c0 : Case (Forms.System.Autia.witness).spec.Fields}
    (hc0 : c0 ∈ (Forms.System.Autia.witness).spec.cases)
    (x : (Forms.System.Autia.witness).spec.Fields)
    (hw : (Forms.System.Autia.witness).spec.encode x = w) {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : RetryOutcome real inv w s1 := by
  obtain ⟨hsel, ks, rfl⟩ := S3SeeRaiseShape.raise_Autia C.prim c0 hc0 real x sX s1 e hDS hrun hsee
  obtain ⟨hS, hHalt, hE, hM, -⟩ := retry_state 63 ks C.ready C.exec C.mem
  have hword : w = 0xD50321BF#32 := by
    obtain ⟨link, second⟩ := x
    have hw' : Forms.System.Autia.encode ⟨link, second⟩ = w := hw
    subst hw'
    simp only at hsel
    rcases bv1_cases link with rfl | rfl <;> rcases bv1_cases second with rfl | rfl <;>
      first | exact absurd hsel (by decide) | decide
  subst hword
  refine Or.inr (Or.inr ⟨Or.inl rfl, ?_, hHalt, hE, hM, armC_autia real sX ks⟩)
  rw [hS]
  exact classifyAbove_none autia_above_none

/-- `AUTIB (hint)`: arm (c) at `0xD50321FF`. -/
theorem case_Autib (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {sX : State} {w : BitVec 32} (C : RetryCtx real inv sX 65 w Forms.System.Autib.form)
    {c0 : Case (Forms.System.Autib.witness).spec.Fields}
    (hc0 : c0 ∈ (Forms.System.Autib.witness).spec.cases)
    (x : (Forms.System.Autib.witness).spec.Fields)
    (hw : (Forms.System.Autib.witness).spec.encode x = w) {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : RetryOutcome real inv w s1 := by
  obtain ⟨hsel, ks, rfl⟩ := S3SeeRaiseShape.raise_Autib C.prim c0 hc0 real x sX s1 e hDS hrun hsee
  obtain ⟨hS, hHalt, hE, hM, -⟩ := retry_state 65 ks C.ready C.exec C.mem
  have hword : w = 0xD50321FF#32 := by
    obtain ⟨link, second⟩ := x
    have hw' : Forms.System.Autib.encode ⟨link, second⟩ = w := hw
    subst hw'
    simp only at hsel
    rcases bv1_cases link with rfl | rfl <;> rcases bv1_cases second with rfl | rfl <;>
      first | exact absurd hsel (by decide) | decide
  subst hword
  refine Or.inr (Or.inr ⟨Or.inr rfl, ?_, hHalt, hE, hM, armC_autib real sX ks⟩)
  rw [hS]
  exact classifyAbove_none autib_above_none

end

end IsaWitness.Std.Cycle.Proof.SeeRetryPacF
