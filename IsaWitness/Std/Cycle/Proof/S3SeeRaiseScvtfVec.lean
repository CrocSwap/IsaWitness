/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeRaiseShape
import all IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixedForms

/-! # Where the vector fixed-point conversion ScvtfVector raises `Error_See`: `immh = 0`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.BtiStep
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore IsaWitness.Std.Cycle.Proof.S3SeeRaisesFp IsaWitness.Std.Cycle.Proof.S3RaisesMore
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesKern IsaWitness.Std.Cycle.Proof.S3SeeCleanForms
open IsaWitness.Std.Cycle.Proof.S3SeeRaiseShape

namespace IsaWitness.Std.Cycle.Proof.S3SeeRaiseScvtfVec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

public section

theorem raise_ScvtfVector (hP : PrimNoSee) : ∀ c ∈ (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness).spec.cases,
    ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness).spec.Fields) (s t : State)
      (e : exception), (c.prog real x).DrawsSafe → (c.prog real x).run s = .error (.User e) t → IsSEE e = true →
      x.immh = 0#4 ∧ ∃ ks, t = bumpsState ks { s with regs := Register.SEE.set 770 s.regs } := by
  see_raise_real hP Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.spec Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.body Forms.ScalarFP.SimdScaledFromFixed.converted

end

end IsaWitness.Std.Cycle.Proof.S3SeeRaiseScvtfVec
