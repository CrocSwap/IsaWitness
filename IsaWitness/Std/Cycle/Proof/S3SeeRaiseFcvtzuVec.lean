/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeRaiseShape
import all IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixedForms

/-! # Where the vector fixed-point conversion FcvtzuVector raises `Error_See`: `immh = 0`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.BtiStep
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore IsaWitness.Std.Cycle.Proof.S3SeeRaisesFp IsaWitness.Std.Cycle.Proof.S3RaisesMore
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesKern IsaWitness.Std.Cycle.Proof.S3SeeCleanForms
open IsaWitness.Std.Cycle.Proof.S3SeeRaiseShape

namespace IsaWitness.Std.Cycle.Proof.S3SeeRaiseFcvtzuVec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

public section

theorem raise_FcvtzuVector (hP : PrimNoSee) : ∀ c ∈ (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness).spec.cases,
    ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness).spec.Fields) (s t : State)
      (e : exception), (c.prog real x).DrawsSafe → (c.prog real x).run s = .error (.User e) t → IsSEE e = true →
      x.immh = 0#4 ∧ ∃ ks, t = bumpsState ks { s with regs := Register.SEE.set 341 s.regs } := by
  see_raise_real hP Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.spec Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.body Forms.ScalarFP.SimdScaledToFixed.converted

end

end IsaWitness.Std.Cycle.Proof.S3SeeRaiseFcvtzuVec
