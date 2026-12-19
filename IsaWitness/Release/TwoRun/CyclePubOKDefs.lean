/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.CycleFrame.Defs
public import IsaWitness.ModelIface.Step.Export.TwoRunCycleMidDefs
public import IsaWitness.ModelIface.Step.TwoRun.CycleEnd.Defs
public import IsaWitness.ModelIface.Step.TwoRun.SSAdvanceReads.Defs
public import IsaWitness.Forms.TwoRun.PublicForm.Defs

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- The per-location premises of the instruction step on a public set. -/
structure CyclePubOK (pub : List Loc) : Prop where
  no : ∀ l ∈ pub, (Loc.bBitVec_32 ._EDSCR).overlaps l = false
  fpA : ∀ l ∈ pub, l ∈ fetchAddrFp ∨ ∀ w ∈ fetchAddrFp, w.overlaps l = false
  amb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false
  cond : ∀ l ∈ pub, ∀ v ∈ condFp, v.overlaps l = false
  rest : ∀ l ∈ pub, l ∈ midRestFp ∨ ∀ v ∈ midRestFp, v.overlaps l = false
  vlow : ∀ l ∈ pub, Forms.TwoRun.isVlow l = false
  fpE : ∀ l ∈ pub, l ∈ endFp ∨ ∀ w ∈ endFp, w.overlaps l = false
  pc : Loc.field ._PC ∈ pub
  reads : ∀ l ∈ endReads, l ∈ pub
  en : ∀ l ∈ ssReads, l ∈ pub
  ss : Loc.field .ShouldAdvanceSS ∈ pub

end IsaWitness.Release.TwoRun
