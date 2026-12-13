/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.SystemTrapSyndrome
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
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
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.ModelIface.Step.Shims

/-!
# C1 building blocks: the EC 0x18 trap and its ISS

`AArch64_SystemAccessTrap tgt 24` from EL0 reaches `AArch64_TakeException tgt rec PC 0` with a
System-register-trap record whose ISS is built from `ThisInstr`; for the feature-ID `MRS` word that
    ISS is
`idTrapIss`. Adapted from `UserView.Decode.systemTrap_handoff`, keeping the syndrome.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

public section

namespace IsaWitness.Std.ArchFacts.C1
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- The ISS the case-24 syndrome builder computes from an instruction word, starting from the zero
    syndrome. -/
def issOf (instr : BitVec 32) : BitVec 25 :=
  let bits := Sail.BitVec.updateSubrange (Zeros (n := 25)) 21 20
      (Sail.BitVec.extractLsb instr 20 19)
  let bits := Sail.BitVec.updateSubrange bits 19 17 (Sail.BitVec.extractLsb instr 7 5)
  let bits := Sail.BitVec.updateSubrange bits 16 14 (Sail.BitVec.extractLsb instr 18 16)
  let bits := Sail.BitVec.updateSubrange bits 13 10 (Sail.BitVec.extractLsb instr 15 12)
  let bits := Sail.BitVec.updateSubrange bits 9 5 (Sail.BitVec.extractLsb instr 4 0)
  let bits := Sail.BitVec.updateSubrange bits 4 1 (Sail.BitVec.extractLsb instr 11 8)
  BitVec.update bits 0 (Bit (BitVec.setWidth 1 (BitVec.join1 [BitVec.access instr 21])))

/-- The builder's ISS of every feature-ID `MRS` word is the architected one (all 2^11 encodings, by
    the
kernel). -/
theorem issOf_mrsIdWord : ∀ (crm op2 : BitVec 3) (rt : BitVec 5),
    issOf (mrsIdWord crm op2 rt) = idTrapIss crm op2 rt := by
  decide +kernel

private theorem pcQuery (s : State) : RQ s (ThisInstrAddr 64) s.regs._PC := by
  intro t same
  exact ⟨t, by rw [IsaWitness.Std.thisInstrAddr_run, same.1], rfl, rfl, rfl, rfl⟩

private theorem wordQuery (s : State) : RQ s (ThisInstr ()) (Register.«__ThisInstr».get s.regs) :=
  by
  intro t same
  apply keeps_of_run
  change ThisInstr () t = .ok (Register.«__ThisInstr».get s.regs) t
  rw [← same.1]
  rfl

private theorem trapSyndrome_keeps (word : BitVec 32) (s : State) :
    ∃ record, Keeps (AArch64_SystemAccessTrapSyndrome word 24) s record ∧
      record.exceptype = .Exception_SystemRegisterTrap ∧
      record.syndrome = issOf (Register.«__ThisInstr».get s.regs) := by
  let t := bumpState 2414 s
  have report : ∃ record : ExceptionRecord, Keeps (ExceptionSyndrome .Exception_SystemRegisterTrap)
      t record ∧
      record.exceptype = .Exception_SystemRegisterTrap ∧ record.syndrome = Zeros (n := 25) :=
    ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨record, produced, kind, zero⟩ := report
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
  have regsEq : before.regs = s.regs := same.1
  refine ⟨report, ⟨before, ran, same.1, same.2.1, same.2.2.1, same.2.2.2⟩, kind, ?_⟩
  show bits = _
  rw [← regsEq]
  unfold issOf
  rw [← zero]

/-- EL0 `AArch64_SystemAccessTrap tgt ec` with `ec = 24` reaches the exception entry with a
System-register-trap record whose ISS is `issOf ThisInstr`, returning to the current PC, vector
    offset 0. -/
theorem trap24_lead (target : BitVec 2) (ec : Int) (s : State) (hec : ec = 24)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0)
    (available : Regime.haveEL s.regs target = true) :
    Lead (AArch64_SystemAccessTrap target ec) s (fun next => ∃ record,
      record.exceptype = .Exception_SystemRegisterTrap ∧
      record.syndrome = issOf (Register.«__ThisInstr».get s.regs) ∧
      next = AArch64_TakeException target record s.regs._PC 0) := by
  subst hec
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
      Bool.and_self, ↓reduceIte, PreSail.readReg_apply, IsaWitness.Std.pstate_get, el0, lower]
  unfold AArch64_SystemAccessTrap
  refine lead_bindv ⟨s, gate, rfl, rfl, rfl, rfl⟩ fun t same => ?_
  have passed : ArmFull.assert true "sail-inputs/03-v8_base.sail:33923.86-33923.87" t = .ok () t :=
    rfl
  refine lr_keep same ⟨t, passed, rfl, rfl, rfl, rfl⟩ fun u stable => ?_
  refine lr (x := ThisInstrAddr 64) stable (pcQuery s) fun v afterPC => ?_
  refine lr (x := ThisInstr ()) afterPC (wordQuery s) fun u stable => ?_
  obtain ⟨record, produced, kind, iss⟩ := trapSyndrome_keeps (Register.«__ThisInstr».get s.regs) u
  have iss' : record.syndrome = issOf (Register.«__ThisInstr».get s.regs) := by rw [iss, stable.1]
  refine lr_keep (x := AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) 24)
      (v := record)
    stable produced fun before _ => ?_
  let action : SailM Unit := AArch64_TakeException target record s.regs._PC 0
  change Lead action before _
  exact lead_refl action before _ ⟨record, kind, iss', rfl⟩

/-- Any register read, at every state of the root's class. -/
theorem rq_readReg {τ : Type} (s : State) (r : RegisterRef Regs τ) : RQ s (readReg r)
    (r.get s.regs) :=
  fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩

end IsaWitness.Std.ArchFacts.C1
