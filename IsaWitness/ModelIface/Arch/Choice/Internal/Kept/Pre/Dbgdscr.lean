/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.CSKeep.Tactic
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-! `CsAuto.DBGDSCRext_write`, which `#cs_gen_stage` (Kept.S01P05) cannot prove within its budget: a
choiceState projection frame (1 s), bridged to `CsKeep`. `#prop_gen` skips a function whose lemma
    exists. -/
namespace IsaWitness.Std.Kit.KeptPre
omit hMF in
def csProj (s : State) := s.choiceState
omit hMF in
open IsaWitness.Std.Kit.Closure.CS in
/-- A choiceState projection frame is `CsKeep` (generic in the program, so nothing is evaluated). -/
theorem csKeep_of_preserves {α : Type} {p : SailM α}
    (h : IsaWitness.Std.Kit.Core.ObservationFrame.Preserves csProj p) : CsKeep p := by
  unfold CsKeep
  intro s
  have hs := h s
  cases hp : p s <;> simp_all [csProj, IsaWitness.Std.Kit.Core.ObservationFrame.stateOf, fin]
set_option maxHeartbeats 2000000 in
source_projection_frame dbgdscr_cs : fun (v : BitVec 32) => DBGDSCRext_write v using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.DBGDSCRext_write
    (v : BitVec 32) :
    CsKeep (DBGDSCRext_write v) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves (IsaWitness.Std.Kit.KeptPre.dbgdscr_cs v)
