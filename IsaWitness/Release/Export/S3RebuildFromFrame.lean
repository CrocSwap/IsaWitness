/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.S3Rebuild
/-! Rebuild using a frame proved for the executed instruction. Useful when a whole
call kind admits effects that the particular encoding excludes. -/
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset keepLocs)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP userP_det)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.Memory.Translation.Scope357
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.S3Rebuild.Start
open IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
open IsaWitness.Release.Export.WordRunOfCode
open IsaWitness.Release.Instruction.Translation.Scope357
namespace IsaWitness.Release.Export.S3RebuildFromFrame
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.S3Rebuild
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Release.Export.CycleKeepsUser IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Std.Release IsaWitness.Release.Export.CodeFetchView
set_option autoImplicit false

theorem kept {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    (B : Start real inv s c acc w sF)
    (hraw : Agree rebuildLocs (seeReset s).regs t.regs) (hcyc : UserCycle real inv s t) :
    CycleReadyKept (seeReset t) ∧ userP (seeReset t) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  have hc : Agree keepLocs (seeReset s).regs t.regs :=
    agree_sub keepLocs_sub hraw
  exact ⟨keeps_of_agree B.H B.hcs B.hWR B.hRS B.hK hcyc hc,
    userP_det _ _ (agree_comp hc (agree_seeReset (by decide) t)) B.hP⟩

end IsaWitness.Release.Export.S3RebuildFromFrame
