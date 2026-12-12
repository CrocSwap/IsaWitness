/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.AccessDecode
public import IsaWitness.Std.Cycle.Proof.FpOnlyCompare
public import IsaWitness.Std.Forms.ScalarFP.CompareForms
import all IsaWitness.Std.Forms.ScalarFP.CompareForms
import all IsaWitness.Std.Forms.ScalarFP.CompareValue
import all IsaWitness.Std.Forms.ScalarFP.CompareValue.Defs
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

theorem compare (kind : Compare.Selection) (fmt : Format) (n m : Fin 32) (signalAll : Bool) :
    AccessExit W x (Compare.program (real := real) kind fmt n m signalAll) := by
  unfold Compare.program
  apply checkFpen
  apply of_fpStop
  cases kind with
  | uncond b => exact FpStop.compareCalculate (real := real) fmt n m b signalAll none
  | cond cond fallback =>
    exact FpStop.control.bump (FpStop.control.test
      (FpStop.compareCalculate (real := real) fmt n m false signalAll (some true))
      (FpStop.compare (some false) fallback))

theorem fcmp (bti : Bool) (v : Fcmp.Fields) :
    AccessExit W x (Fcmp.body real bti v) := by
  have good (fmt : Format) : AccessExit W x (Fcmp.valid real bti fmt v) :=
    eodW bti (compare (real := real) _ _ _ _ _)
  have bad : AccessExit W x (Fcmp.invalid bti) := eodW bti AccessExit.undefined
  unfold Fcmp.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fcmpCases (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : Fcmp.Fields) (cs : Case Fcmp.Fields) (hc : cs ∈ Fcmp.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  realCases (D := Fcmp.body) hd hs (fun b => fcmp b v) cs hc

theorem fcmpe (bti : Bool) (v : Fcmpe.Fields) :
    AccessExit W x (Fcmpe.body real bti v) := by
  have good (fmt : Format) : AccessExit W x (Fcmpe.valid real bti fmt v) :=
    eodW bti (compare (real := real) _ _ _ _ _)
  have bad : AccessExit W x (Fcmpe.invalid bti) := eodW bti AccessExit.undefined
  unfold Fcmpe.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fcmpeCases (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : Fcmpe.Fields) (cs : Case Fcmpe.Fields) (hc : cs ∈ Fcmpe.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  realCases (D := Fcmpe.body) hd hs (fun b => fcmpe b v) cs hc

theorem fccmp (bti : Bool) (v : Fccmp.Fields) :
    AccessExit W x (Fccmp.body real bti v) := by
  have good (fmt : Format) : AccessExit W x (Fccmp.valid real bti fmt v) :=
    eodW bti (compare (real := real) _ _ _ _ _)
  have bad : AccessExit W x (Fccmp.invalid bti) := eodW bti AccessExit.undefined
  unfold Fccmp.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fccmpCases (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : Fccmp.Fields) (cs : Case Fccmp.Fields) (hc : cs ∈ Fccmp.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  realCases (D := Fccmp.body) hd hs (fun b => fccmp b v) cs hc

theorem fccmpe (bti : Bool) (v : Fccmpe.Fields) :
    AccessExit W x (Fccmpe.body real bti v) := by
  have good (fmt : Format) : AccessExit W x (Fccmpe.valid real bti fmt v) :=
    eodW bti (compare (real := real) _ _ _ _ _)
  have bad : AccessExit W x (Fccmpe.invalid bti) := eodW bti AccessExit.undefined
  unfold Fccmpe.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fccmpeCases (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : Fccmpe.Fields) (cs : Case Fccmpe.Fields) (hc : cs ∈ Fccmpe.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  realCases (D := Fccmpe.body) hd hs (fun b => fccmpe b v) cs hc

end AccessExit
end
end IsaWitness.Std.Cycle.Proof
