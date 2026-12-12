/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.AccessDecode
public import IsaWitness.Std.Cycle.Proof.FpOnlyMinMax
public import IsaWitness.Std.Cycle.Proof.CalculationExit
public import IsaWitness.Std.Forms.ScalarFP.SignForms
import all IsaWitness.Std.Forms.ScalarFP.SignForms
public import IsaWitness.Std.Forms.ScalarFP.MinMaxForms
import all IsaWitness.Std.Forms.ScalarFP.MinMaxForms
import all IsaWitness.Std.Forms.ScalarFP.MinMaxValue
import all IsaWitness.Std.Forms.ScalarFP.SignValue.Defs
import all IsaWitness.Std.Base.Schema.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace AccessExit
variable {W : Footprint} {x : State}

variable {real : Type} [SailReal real]


theorem sign (neg : Bool) (fmt : Format) (d n : Fin 32) :
    AccessExit W x (Sign.program real neg fmt d n) := by
  unfold Sign.program
  apply AccessExit.calc
  intro a ctrl
  apply FpOnly.sign

theorem fabs (bti : Bool) (v : Fabs.Fields) :
    AccessExit W x (Fabs.body real bti v) := by
  have good (fmt : Format) : AccessExit W x (Fabs.valid real bti fmt v) :=
    closed.bumps _ (eodW bti (sign (real := real) _ _ _ _))
  have bad : AccessExit W x (Fabs.invalid bti) := eodW bti AccessExit.undefined
  unfold Fabs.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fabsCases (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : Fabs.Fields) (cs : Case Fabs.Fields) (hc : cs ∈ Fabs.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  realCases (D := Fabs.body) hd hs (fun b => fabs b v) cs hc

theorem fneg (bti : Bool) (v : Fneg.Fields) :
    AccessExit W x (Fneg.body real bti v) := by
  have good (fmt : Format) : AccessExit W x (Fneg.valid real bti fmt v) :=
    closed.bumps _ (eodW bti (sign (real := real) _ _ _ _))
  have bad : AccessExit W x (Fneg.invalid bti) := eodW bti AccessExit.undefined
  unfold Fneg.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fnegCases (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : Fneg.Fields) (cs : Case Fneg.Fields) (hc : cs ∈ Fneg.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  realCases (D := Fneg.body) hd hs (fun b => fneg b v) cs hc


variable [SailReal.Laws real]

theorem minMax (fmt : Format) (minimum numeric : Bool) (d n m : Fin 32) :
    AccessExit W x (MinMax.program (real := real) fmt minimum numeric d n m) := by
  unfold MinMax.program
  apply AccessExit.calc
  intro a ctrl
  apply FpOnly.minMaxValue

theorem scalarMinMax (site : Nat) (bti minimum numeric : Bool) (ftype : BitVec 2) (d n m : Fin 32) :
    AccessExit W x (MinMax.scalarProg real site bti minimum numeric ftype d n m) := by
  have good (fmt : Format) : AccessExit W x (MinMax.accept real site bti fmt minimum numeric d n m) :=
    closed.bump (eodW bti (minMax (real := real) fmt minimum numeric d n m))
  have bad : AccessExit W x (MinMax.reject bti) := eodW bti AccessExit.undefined
  unfold MinMax.scalarProg
  cases Format.select ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fmax (bti : Bool) (v : MinMax.Fmax.Fields) :
    AccessExit W x (MinMax.Fmax.body real bti v) := by
  rw [MinMax.Fmax.body, Case.ofLawful_prog]
  unfold MinMax.Fmax.tail
  apply scalarMinMax

theorem fmaxCases (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : MinMax.Fmax.Fields) (cs : Case MinMax.Fmax.Fields) (hc : cs ∈ MinMax.Fmax.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  realCases (D := MinMax.Fmax.body) hd hs (fun b => fmax b v) cs hc

theorem fmin (bti : Bool) (v : MinMax.Fmin.Fields) :
    AccessExit W x (MinMax.Fmin.body real bti v) := by
  rw [MinMax.Fmin.body, Case.ofLawful_prog]
  unfold MinMax.Fmin.tail
  apply scalarMinMax

theorem fminCases (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : MinMax.Fmin.Fields) (cs : Case MinMax.Fmin.Fields) (hc : cs ∈ MinMax.Fmin.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  realCases (D := MinMax.Fmin.body) hd hs (fun b => fmin b v) cs hc

theorem fmaxnm (bti : Bool) (v : MinMax.Fmaxnm.Fields) :
    AccessExit W x (MinMax.Fmaxnm.body real bti v) := by
  rw [MinMax.Fmaxnm.body, Case.ofLawful_prog]
  unfold MinMax.Fmaxnm.tail
  apply scalarMinMax

theorem fmaxnmCases (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : MinMax.Fmaxnm.Fields) (cs : Case MinMax.Fmaxnm.Fields) (hc : cs ∈ MinMax.Fmaxnm.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  realCases (D := MinMax.Fmaxnm.body) hd hs (fun b => fmaxnm b v) cs hc

theorem fminnm (bti : Bool) (v : MinMax.Fminnm.Fields) :
    AccessExit W x (MinMax.Fminnm.body real bti v) := by
  rw [MinMax.Fminnm.body, Case.ofLawful_prog]
  unfold MinMax.Fminnm.tail
  apply scalarMinMax

theorem fminnmCases (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : MinMax.Fminnm.Fields) (cs : Case MinMax.Fminnm.Fields) (hc : cs ∈ MinMax.Fminnm.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  realCases (D := MinMax.Fminnm.body) hd hs (fun b => fminnm b v) cs hc

end AccessExit
end
end IsaWitness.Std.Cycle.Proof
