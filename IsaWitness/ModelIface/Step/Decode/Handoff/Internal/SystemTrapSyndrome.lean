/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.BranchTargetEntry
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.UndefEntry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.UndefEntry
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

theorem pcQuery (s : State) : RQ s (ThisInstrAddr 64) s.regs._PC := by
  intro t same
  exact ⟨t, by rw [thisInstrAddr_run, same.1], rfl, rfl, rfl, rfl⟩

theorem wordQuery (s : State) : RQ s (ThisInstr ()) (Register.«__ThisInstr».get s.regs) := by
  intro t same
  apply keeps_of_run
  change ThisInstr () t = .ok (Register.«__ThisInstr».get s.regs) t
  rw [← same.1]
  rfl

theorem trapSyndrome_keeps (word : BitVec 32) (s : State) :
    ∃ record, Keeps (AArch64_SystemAccessTrapSyndrome word 24) s record ∧
      record.exceptype = .Exception_SystemRegisterTrap ∧ record.pavalid = false := by
  let t := bumpState 2414 s
  have report : ∃ record : ExceptionRecord, Keeps (ExceptionSyndrome .Exception_SystemRegisterTrap)
      t record ∧
      record.exceptype = .Exception_SystemRegisterTrap ∧ record.pavalid = false :=
    ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨record, produced, kind, noPa⟩ := report
  have drawn : ∃ discarded,
      (do let l ← PreSail.occLabel 2414; undefined_ExceptionRecord l () : SailM ExceptionRecord) s =
      .ok discarded t := ⟨_, rfl⟩
  obtain ⟨_, exactDraw⟩ := drawn
  obtain ⟨before, selected, same⟩ := produced
  have wordRead : ThisInstr () before = .ok (Register.«__ThisInstr».get before.regs) before := rfl
  let instr := Register.«__ThisInstr».get before.regs
  let bits := Sail.BitVec.updateSubrange record.syndrome 21 20 (Sail.BitVec.extractLsb instr 20 19)
  let bits := Sail.BitVec.updateSubrange bits 19 17 (Sail.BitVec.extractLsb instr 7 5)
  let bits := Sail.BitVec.updateSubrange bits 16 14 (Sail.BitVec.extractLsb instr 18 16)
  let bits := Sail.BitVec.updateSubrange bits 13 10 (Sail.BitVec.extractLsb instr 15 12)
  let bits := Sail.BitVec.updateSubrange bits 9 5 (Sail.BitVec.extractLsb instr 4 0)
  let bits := Sail.BitVec.updateSubrange bits 4 1 (Sail.BitVec.extractLsb instr 11 8)
  let bits := BitVec.update bits 0 (Bit (BitVec.setWidth 1 (BitVec.join1 [BitVec.access instr 21])))
  let report : ExceptionRecord := { record with syndrome := bits }
  have ran : AArch64_SystemAccessTrapSyndrome word 24 s = .ok report before := by
    unfold AArch64_SystemAccessTrapSyndrome
    simp only [Regime.bind_okS exactDraw, Regime.bind_okS selected, Regime.bind_okS wordRead]
    rfl
  exact ⟨report, ⟨before, ran, same.1, same.2.1, same.2.2.1, same.2.2.2⟩, kind, noPa⟩


end IsaWitness.Std.UserView.Decode
