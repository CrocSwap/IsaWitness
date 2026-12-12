/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.CheckedFpCompare
public import IsaWitness.Std.Cycle.Proof.CheckedFpWidth
public import IsaWitness.Std.Cycle.Proof.CheckedGprFp
public import IsaWitness.Std.Cycle.Proof.IntegralExit
public import IsaWitness.Std.Cycle.Proof.SimdIntegralExit
public import IsaWitness.Std.Cycle.Proof.CheckedFpImm
public import IsaWitness.Std.Cycle.Proof.SimdScaledExit
public import IsaWitness.Std.Cycle.Proof.SimdUnscaledExit
public import IsaWitness.Std.Cycle.Proof.SimdToFixedExit
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

@[expose] noncomputable def formsFpFamilies : List Form :=
  formsFpScalar ++
  formsFpWidth ++
  formsFpMoves ++
  formsGprFp ++
  formsFpIntegral ++
  formsFpSimdIntegral ++
  formsFpImm ++
  formsSimdScaled ++
  formsSimdUnscaled ++
  formsSimdToFixed

theorem checkedFpFamilies : CheckedAccess formsFpFamilies :=
  (CheckedAccess.append (CheckedAccess.append (CheckedAccess.append (CheckedAccess.append (CheckedAccess.append (CheckedAccess.append (CheckedAccess.append (CheckedAccess.append (CheckedAccess.append checkedFpScalar checkedFpWidth) checkedFpMoves) checkedGprFp) checkedFpIntegral) checkedFpSimdIntegral) checkedFpImm) checkedSimdScaled) checkedSimdUnscaled) checkedSimdToFixed)

theorem formsFpFamilies_length : formsFpFamilies.length = 132 := by
  simp only [formsFpFamilies, formsFpScalar, formsFpArithmetic, formsFpNegPrecision, formsFpCompareSign,
    formsFpWidth, formsFpMoves, formsGprFp, formsFpIntegral, formsFpSimdIntegral, formsFpImm, formsSimdScaled, formsSimdUnscaled, formsSimdToFixed,
    List.length_append, List.length_cons, List.length_nil]
  <;> rfl

end
end IsaWitness.Std.Cycle.Proof

