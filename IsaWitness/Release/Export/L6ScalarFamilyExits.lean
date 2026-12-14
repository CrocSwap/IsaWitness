/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6GuardActual
public import IsaWitness.Release.Export.L6CheckedFpScalar
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.S3Undef

public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.L6.L2
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts

namespace IsaWitness.Release.Export.L6Access
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : FpEntry := fpEntry

private theorem splitFamilies {a b : List Form} (h : CheckedAccess (a ++ b)) :
    CheckedAccess a ∧ CheckedAccess b :=
  ⟨fun f hf => h f (List.mem_append.mpr (.inl hf)),
   fun f hf => h f (List.mem_append.mpr (.inr hf))⟩

private theorem compareSign :
    CheckedAccess [Fcmp.form, Fcmpe.form, Fccmp.form, Fccmpe.form] ∧
    CheckedAccess [Fabs.form, Fneg.form, MinMax.Fmin.form, MinMax.Fmax.form,
      MinMax.Fminnm.form, MinMax.Fmaxnm.form] :=
  splitFamilies checkedFpCompareSign_actual

theorem compareExit :
    CheckedAccess [Fcmp.form, Fcmpe.form, Fccmp.form, Fccmpe.form] :=
  compareSign.1

theorem minMaxExit :
    CheckedAccess [Fabs.form, Fneg.form, MinMax.Fmin.form, MinMax.Fmax.form,
      MinMax.Fminnm.form, MinMax.Fmaxnm.form] :=
  compareSign.2

open IsaWitness.Forms.Impl.Forms.ScalarFP.NegatedArithmetic

private theorem negPrecision :
    CheckedAccess [Fmsub.form, Fnmadd.form, Fnmsub.form, Fnmul.form] ∧
    CheckedAccess [Fcvt.form] :=
  splitFamilies (checkedFpNegPrecision trapProjection)

theorem precisionExit : CheckedAccess [Fcvt.form] := negPrecision.2

theorem negatedExit :
    CheckedAccess [Fmsub.form, Fnmadd.form, Fnmsub.form, Fnmul.form] :=
  negPrecision.1

end IsaWitness.Release.Export.L6Access
