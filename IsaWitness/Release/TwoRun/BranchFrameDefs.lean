/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetOffDefs

/-! Branch recording locations and register-operation write sets. -/

@[expose] public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.Std.UserView.SpeQuery (speReads)
set_option autoImplicit false

/-- A general-purpose register location. -/
def isGprLoc : Loc → Bool
  | .gpr _ => true
  | _ => false

/-- The locations `BrbeOffR` reads. -/
def brbeLocs : List Loc := [.pstate .EL, .field .FeatureImpl, .bBitVec_64 .MDCR_EL3]

/-- `ADD` (shifted register) writes without `PSTATE.EL`. -/
noncomputable def addWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data.writes.filter (· != .pstate .EL)
/-- `SUB` (shifted register) writes without `PSTATE.EL`. -/
noncomputable def subWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data.writes.filter (· != .pstate .EL)
/-- `AND` (shifted register) writes without `PSTATE.EL`. -/
noncomputable def andWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.LogicalShift.And.data.writes.filter (· != .pstate .EL)
/-- `BIC` (shifted register) writes without `PSTATE.EL`. -/
noncomputable def bicWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data.writes.filter (· != .pstate .EL)
/-- `ORN` (shifted register) writes without `PSTATE.EL`. -/
noncomputable def ornWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data.writes.filter (· != .pstate .EL)
/-- `ORR` (shifted register) writes without `PSTATE.EL`. -/
noncomputable def orrWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.writes.filter (· != .pstate .EL)
/-- `UBFM` writes without `PSTATE.EL`. -/
noncomputable def ubfmWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.Bitfield.Ubfm.data.writes.filter (· != .pstate .EL)

end IsaWitness.Release.TwoRun
