/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryCertF
public import IsaWitness.Std.Cycle.Proof.S3SeeRaiseFcvtzsVec
public import IsaWitness.Std.Cycle.Proof.S3SeeRaiseFcvtzuVec
public import IsaWitness.Std.Cycle.Proof.S3SeeRaiseScvtfVec
public import IsaWitness.Std.Cycle.Proof.S3SeeRaiseUcvtfVec

/-!
# SEE retry of the AdvSIMD raisers (decisions 234, 236)

The eight AdvSIMD SEE raisers raise `Error_See` exactly when `immh = 0`, so the word lies in the cube
`w &&& 0xBFF8FC00 = V` of the form's opcode.
- `RSHRN`, `SQRSHRN`, `UQRSHRN`, `SQRSHRUN` (vector) and `FCVTZU` (vector, fixed-point): no form above the raiser on
  the cube, and the retried decode falls through to the AdvSIMD group's final clause (arm (b)).
- `FCVTZS` (vector, fixed-point): the retry re-decodes to the form at SEE 405 (arm (a)).
- `SCVTF`, `UCVTF` (vector, fixed-point): their fields exclude the cube (`avoidsEarlier`), so they never raise.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.SeeRetryArms IsaWitness.Std.Cycle.Proof.SeeAboveCert
open IsaWitness.Std.Cycle.Proof.SeeRetryCertF

namespace IsaWitness.Std.Cycle.Proof.SeeRetrySimdF
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The word of an `immh = 0` encoding lies in its cube: bit by bit over the encoding's concatenation. -/
local macro "cube_tac" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega))

public section

theorem cube_rshrn (x : Forms.VectorArithmetic.Rshrn.Fields) (h : x.immh = 0#4) :
    Forms.VectorArithmetic.Rshrn.encode x &&& 0xBFF8FC00#32 = 0x0F008C00#32 := by
  simp only [Forms.VectorArithmetic.Rshrn.encode, h]; cube_tac

theorem cube_sqrshrn (x : Forms.VectorArithmetic.SqrshrnVector.Fields) (h : x.immh = 0#4) :
    Forms.VectorArithmetic.SqrshrnVector.encode x &&& 0xBFF8FC00#32 = 0x0F009C00#32 := by
  simp only [Forms.VectorArithmetic.SqrshrnVector.encode, h]; cube_tac

theorem cube_uqrshrn (x : Forms.VectorArithmetic.UqrshrnVector.Fields) (h : x.immh = 0#4) :
    Forms.VectorArithmetic.UqrshrnVector.encode x &&& 0xBFF8FC00#32 = 0x2F009C00#32 := by
  simp only [Forms.VectorArithmetic.UqrshrnVector.encode, h]; cube_tac

theorem cube_sqrshrun (x : Forms.VectorArithmetic.SqrshrunVector.Fields) (h : x.immh = 0#4) :
    Forms.VectorArithmetic.SqrshrunVector.encode x &&& 0xBFF8FC00#32 = 0x2F008C00#32 := by
  simp only [Forms.VectorArithmetic.SqrshrunVector.encode, h]; cube_tac

theorem cube_fcvtzs (x : Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.Fields) (h : x.immh = 0#4) :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode x &&& 0xBFF8FC00#32 = 0x0F00FC00#32 := by
  simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode, h]; cube_tac

theorem cube_fcvtzu (x : Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.Fields) (h : x.immh = 0#4) :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode x &&& 0xBFF8FC00#32 = 0x2F00FC00#32 := by
  simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode, h]; cube_tac

theorem cube_scvtf (x : Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.Raw.Fields) (h : x.immh = 0#4) :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.Raw.encode x &&& 0xBFF8FC00#32 = 0x0F00E400#32 := by
  simp only [Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.Raw.encode, h]; cube_tac

theorem cube_ucvtf (x : Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.Raw.Fields) (h : x.immh = 0#4) :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.Raw.encode x &&& 0xBFF8FC00#32 = 0x2F00E400#32 := by
  simp only [Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.Raw.encode, h]; cube_tac

/-- `Rshrn`: arm (b). -/
theorem case_Rshrn (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses} {sX : State}
    {w : BitVec 32} (C : RetryCtx real inv sX 744 w Forms.VectorArithmetic.Rshrn.form) {c0 : Case (Forms.VectorArithmetic.Rshrn.witness).spec.Fields}
    (hc0 : c0 ∈ (Forms.VectorArithmetic.Rshrn.witness).spec.cases) (x : (Forms.VectorArithmetic.Rshrn.witness).spec.Fields)
    (hw : (Forms.VectorArithmetic.Rshrn.witness).spec.encode x = w) {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : RetryOutcome real inv w s1 := by
  obtain ⟨hG, ks, rfl⟩ := S3SeeRaiseShape.raise_Rshrn C.prim c0 hc0 real x sX s1 e hDS hrun hsee
  have cube := cube_rshrn x hG
  rw [show Forms.VectorArithmetic.Rshrn.encode x = w from hw] at cube
  exact armB_simd real 744 ks C.ready C.exec C.mem cube (by decide +kernel) Decode.SimdSegments.fallthrough_rshrn
    (by decide) (by decide)

/-- `SqrshrnVector`: arm (b). -/
theorem case_SqrshrnVector (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses} {sX : State}
    {w : BitVec 32} (C : RetryCtx real inv sX 920 w Forms.VectorArithmetic.SqrshrnVector.form) {c0 : Case (Forms.VectorArithmetic.SqrshrnVector.witness).spec.Fields}
    (hc0 : c0 ∈ (Forms.VectorArithmetic.SqrshrnVector.witness).spec.cases) (x : (Forms.VectorArithmetic.SqrshrnVector.witness).spec.Fields)
    (hw : (Forms.VectorArithmetic.SqrshrnVector.witness).spec.encode x = w) {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : RetryOutcome real inv w s1 := by
  obtain ⟨hG, ks, rfl⟩ := S3SeeRaiseShape.raise_SqrshrnVector C.prim c0 hc0 real x sX s1 e hDS hrun hsee
  have cube := cube_sqrshrn x hG
  rw [show Forms.VectorArithmetic.SqrshrnVector.encode x = w from hw] at cube
  exact armB_simd real 920 ks C.ready C.exec C.mem cube (by decide +kernel) Decode.SimdSegments.fallthrough_sqrshrnVector
    (by decide) (by decide)

/-- `UqrshrnVector`: arm (b). -/
theorem case_UqrshrnVector (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses} {sX : State}
    {w : BitVec 32} (C : RetryCtx real inv sX 924 w Forms.VectorArithmetic.UqrshrnVector.form) {c0 : Case (Forms.VectorArithmetic.UqrshrnVector.witness).spec.Fields}
    (hc0 : c0 ∈ (Forms.VectorArithmetic.UqrshrnVector.witness).spec.cases) (x : (Forms.VectorArithmetic.UqrshrnVector.witness).spec.Fields)
    (hw : (Forms.VectorArithmetic.UqrshrnVector.witness).spec.encode x = w) {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : RetryOutcome real inv w s1 := by
  obtain ⟨hG, ks, rfl⟩ := S3SeeRaiseShape.raise_UqrshrnVector C.prim c0 hc0 real x sX s1 e hDS hrun hsee
  have cube := cube_uqrshrn x hG
  rw [show Forms.VectorArithmetic.UqrshrnVector.encode x = w from hw] at cube
  exact armB_simd real 924 ks C.ready C.exec C.mem cube (by decide +kernel) Decode.SimdSegments.fallthrough_uqrshrnVector
    (by decide) (by decide)

/-- `SqrshrunVector`: arm (b). -/
theorem case_SqrshrunVector (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses} {sX : State}
    {w : BitVec 32} (C : RetryCtx real inv sX 928 w Forms.VectorArithmetic.SqrshrunVector.form) {c0 : Case (Forms.VectorArithmetic.SqrshrunVector.witness).spec.Fields}
    (hc0 : c0 ∈ (Forms.VectorArithmetic.SqrshrunVector.witness).spec.cases) (x : (Forms.VectorArithmetic.SqrshrunVector.witness).spec.Fields)
    (hw : (Forms.VectorArithmetic.SqrshrunVector.witness).spec.encode x = w) {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : RetryOutcome real inv w s1 := by
  obtain ⟨hG, ks, rfl⟩ := S3SeeRaiseShape.raise_SqrshrunVector C.prim c0 hc0 real x sX s1 e hDS hrun hsee
  have cube := cube_sqrshrun x hG
  rw [show Forms.VectorArithmetic.SqrshrunVector.encode x = w from hw] at cube
  exact armB_simd real 928 ks C.ready C.exec C.mem cube (by decide +kernel) Decode.SimdSegments.fallthrough_sqrshrunVector
    (by decide) (by decide)

/-- `FcvtzuVector`: arm (b). -/
theorem case_FcvtzuVector (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses} {sX : State}
    {w : BitVec 32} (C : RetryCtx real inv sX 341 w Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.form) {c0 : Case (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness).spec.Fields}
    (hc0 : c0 ∈ (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness).spec.cases) (x : (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness).spec.Fields)
    (hw : (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness).spec.encode x = w) {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : RetryOutcome real inv w s1 := by
  obtain ⟨hG, ks, rfl⟩ := S3SeeRaiseFcvtzuVec.raise_FcvtzuVector C.prim c0 hc0 real x sX s1 e hDS hrun hsee
  have cube := cube_fcvtzu x hG
  rw [show Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode x = w from hw] at cube
  exact armB_simd real 341 ks C.ready C.exec C.mem cube (by decide +kernel) Decode.SimdSegments.fallthrough_fcvtzuVector
    (by decide) (by decide)

/-- `FcvtzsVector`: arm (a), the retry re-decodes to the form at SEE 405. -/
theorem case_FcvtzsVector (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses} {sX : State}
    {w : BitVec 32} (C : RetryCtx real inv sX 339 w Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.form)
    {c0 : Case (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness).spec.Fields}
    (hc0 : c0 ∈ (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness).spec.cases)
    (x : (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness).spec.Fields)
    (hw : (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness).spec.encode x = w) {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : RetryOutcome real inv w s1 := by
  obtain ⟨hG, ks, rfl⟩ := S3SeeRaiseFcvtzsVec.raise_FcvtzsVector C.prim c0 hc0 real x sX s1 e hDS hrun hsee
  have cube := cube_fcvtzs x hG
  rw [show Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode x = w from hw] at cube
  exact armA_cert real C ks 405 cube (by decide +kernel) (by decide)

/-- `ScvtfVector`: its fields exclude the `immh = 0` cube, so it never raises `Error_See`. -/
theorem case_ScvtfVector (real : Type) [SailReal real] [SailReal.Laws real] {c0 : Case (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness).spec.Fields}
    (hP : PrimNoSee) (hc0 : c0 ∈ (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness).spec.cases) (x : (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness).spec.Fields)
    {sX : State} {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : False := by
  obtain ⟨hG, -⟩ := S3SeeRaiseScvtfVec.raise_ScvtfVector hP c0 hc0 real x sX s1 e hDS hrun hsee
  exact x.property (cube_scvtf x.val hG)

/-- `UcvtfVector`: its fields exclude the `immh = 0` cube, so it never raises `Error_See`. -/
theorem case_UcvtfVector (real : Type) [SailReal real] [SailReal.Laws real] {c0 : Case (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.witness).spec.Fields}
    (hP : PrimNoSee) (hc0 : c0 ∈ (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.witness).spec.cases) (x : (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.witness).spec.Fields)
    {sX : State} {e : exception} {s1 : State}
    (hDS : (c0.prog real x).DrawsSafe) (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) : False := by
  obtain ⟨hG, -⟩ := S3SeeRaiseUcvtfVec.raise_UcvtfVector hP c0 hc0 real x sX s1 e hDS hrun hsee
  exact x.property (cube_ucvtf x.val hG)

end

end IsaWitness.Std.Cycle.Proof.SeeRetrySimdF
