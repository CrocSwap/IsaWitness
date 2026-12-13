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
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.BtiEntryCtx
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate.Proof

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

/-- System access trap class 0x18 uses the live instruction word when forming
the system-register report and returns to the faulting PC. -/
theorem systemTrap_handoff (target : BitVec 2) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0)
    (available : haveEL s.regs target = true) :
    Lead (AArch64_SystemAccessTrap target 24) s (fun next => ∃ record,
      record.exceptype = .Exception_SystemRegisterTrap ∧ record.pavalid = false ∧
      next = AArch64_TakeException target record s.regs._PC 0) := by
  have gate : (do
    if ((← do (pure ((← do (HaveEL target)) && ((target != EL0) : Bool)))) : Bool)
    then do
      let p ← readReg Register.PSTATE
      pure (BitVec.toNat target ≥b BitVec.toNat p.EL)
    else pure false : SailM Bool) s = .ok true s := by
    have level := IsaWitness.Std.Regime.haveEL_run target s
    rw [available] at level
    have nonzero : (target != EL0) = true := by simpa using upper
    have lower : (BitVec.toNat target ≥b BitVec.toNat EL0) = true := by
      change decide (target.toNat ≥ 0) = true
      simp
    simp only [bind, EStateM.bind, pure, EStateM.pure, level, nonzero,
      Bool.and_self, ↓reduceIte, PreSail.readReg_apply, pstate_get, el0, lower]
  unfold AArch64_SystemAccessTrap
  refine lead_bindv ⟨s, gate, rfl, rfl, rfl, rfl⟩ fun t same => ?_
  have passed : ArmFull.assert true "sail-inputs/03-v8_base.sail:33923.86-33923.87" t = .ok () t :=
    rfl
  refine lr_keep same ⟨t, passed, rfl, rfl, rfl, rfl⟩ fun u stable => ?_
  refine lr (x := ThisInstrAddr 64) stable (pcQuery s) fun v afterPC => ?_
  refine lr (x := ThisInstr ()) afterPC (wordQuery s) fun u stable => ?_
  obtain ⟨record, produced, kind, noPa⟩ := trapSyndrome_keeps (Register.«__ThisInstr».get s.regs) u
  refine lr_keep (x := AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) 24)
      (v := record)
    stable produced fun before _ => ?_
  let action : SailM Unit := AArch64_TakeException target record s.regs._PC 0
  change Lead action before _
  exact lead_refl action before _ ⟨record, kind, noPa, rfl⟩

end IsaWitness.Std.UserView.Decode
end
