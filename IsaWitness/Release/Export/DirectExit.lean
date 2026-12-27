/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.Internal.S3El3TrapHandoffs
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.CycleAssembly
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.EntryEndRegs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.OtherCycleSyndrome
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.UserStepConditions
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserEntry
public import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Ec
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.CycleEpilogue
public import IsaWitness.ModelIface.Step.Export.UserFpEpilogue
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.FpLower
public import IsaWitness.Release.Export.FaultCases
public import IsaWitness.Release.Export.Faults

/-! Direct exception calls preserve the faulting PC for each admitted exception level. -/

open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User
open IsaWitness.ModelIface.Step.Export.UserFp
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Release.Export.FormInventory
namespace IsaWitness.Release.Export.Faults
set_option autoImplicit false
public section

theorem availableEL2 {r : Regs} (h : SimdAccess.el2At r = true) :
    haveEL r EL2 = true := by
  unfold SimdAccess.el2At SimdAccess.hasEL2 at h
  unfold haveEL
  simp only [Bool.and_eq_true] at h
  simp only [show (EL2 == EL0 || EL2 == EL1) = false from rfl, show (EL2 == EL2) = true from rfl,
    Bool.false_eq_true, ite_false, ite_true, h.1, Bool.true_or]

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]

variable {inv : InventoryWitnesses}
variable {real : Type} [SailReal real] [SailReal.Laws real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    [RestoreAlg.Facts] [RestoreCompose.Facts]

end
end IsaWitness.Release.Export.Faults
