/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Forms.Export.InstructionData.AddSubImm.Data
public import IsaWitness.ModelIface.Step.Export.MappedWitness

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

namespace IsaWitness.Release.Export.D2049.SvebKit7

set_option autoImplicit false
set_option linter.unusedVariables false
open IsaWitness.Std

/-- A witness-only `SailReal` carrier on core `Rat` operations (`sqrt?` always `none`); no claim is stated at it. -/
@[instance_reducible] def ratReal : SailReal Rat where
  ofInt n := (n : Rat)
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  floor := Rat.floor
  le a b := decide (a ≤ b)
  lt a b := decide (a < b)
  beq a b := decide (a = b)
  sqrt? _ := none

abbrev addE := IsaWitness.Forms.Impl.Forms.AddSubImm.execSpec false false

end IsaWitness.Release.Export.D2049.SvebKit7
