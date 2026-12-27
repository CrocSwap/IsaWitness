/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.CycleKeepsUserSplitPL
public import IsaWitness.Release.Export.ExcCallOk
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Release.Export.WordScope357
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.ReadableLeaf
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcClassify
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.TakenRegsFP
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.Cycle.Export.S3Census
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Memory.Translation.Scope357
open IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.ExcCallOk
namespace IsaWitness.Release.Export.CycleKeepsUserSplitPLWitness
open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.ModelIface.Arch.S3Fetch
set_option autoImplicit false

theorem data_EL : ∀ y ∈ s3DataLocs, y.overlaps (.pstate .EL) = false := by decide +kernel

theorem overlaps_EL {y : Loc} (h : LocAlg.overlap (.pstate .EL) y = false) :
    y.overlaps (.pstate .EL) = false := by
  have e1 : y.overlaps (.pstate .EL) = (y == .pstate .EL) := by cases y <;> rfl
  have e2 : LocAlg.overlap (.pstate .EL) y = (.pstate .EL == y) := by cases y <;> rfl
  rw [e2] at h
  rw [e1]
  simp only [beq_eq_false_iff_ne, ne_eq] at h ⊢
  exact fun e => h e.symm

/-- No census update writes `PSTATE.EL`. -/
theorem census_EL {W : Footprint} {g : State → Regs → Regs} {fp : Footprint}
    (h : CensusSet W g fp) : ∀ y ∈ fp, y.overlaps (.pstate .EL) = false := by
  intro y hy
  rcases h.2 with hd | hb
  · exact data_EL y (hd y hy)
  · exact overlaps_EL (hb.1.1 _ (by simp [readyEqLocs]) y hy)

/-- The census at every case of a `fullInventory` form. -/
theorem census_steps {f : Form} {W : FormWitness f}
    (hW : IsaWitness.Release.Export.FormInventory.fullInventory f = some W)
    (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case W.spec.Fields)
    (hc : cs ∈ W.spec.cases) (x : W.spec.Fields) :
    ProgSetsSat (CensusSet (censusWritesFp W)) (cs.prog real x) := by
  have hdata : IsaWitness.Release.Export.FormInventory.fullInstance.data =
      IsaWitness.Forms.Table.SeeCleanData.fullData := rfl
  unfold IsaWitness.Release.Export.FormInventory.fullInventory
    IsaWitness.Forms.Api.Instance.inventory at hW
  split at hW
  · rename_i d hd
    cases hW
    exact (IsaWitness.Forms.Export.CensusFull.fullData_censusFpOK f d (hdata ▸ hd)
      (IsaWitness.Release.Export.FormInventory.fullInstance.valid f d hd)).1 real cs hc x
  · cases hW

end IsaWitness.Release.Export.CycleKeepsUserSplitPLWitness
