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
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

private theorem pcQuery (s : State) : RQ s (ThisInstrAddr 64) s.regs._PC := by
  intro t same
  exact ⟨t, by rw [thisInstrAddr_run, same.1], rfl, rfl, rfl, rfl⟩

private theorem pacRecord (kind : Exception) (s : State) :
    ∃ record, Keeps (ExceptionSyndrome kind) s record ∧
      record.exceptype = kind ∧ record.pavalid = false :=
  ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- An available higher target passes the PAC-use assertion and receives the
literal trap report for the instruction's current PC. -/
theorem pacTrap_handoff (target : BitVec 2) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0)
    (available : haveEL s.regs target = true) :
    Lead (TrapPACUse target) s (fun next => ∃ record,
      record.exceptype = .Exception_PACTrap ∧ record.pavalid = false ∧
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
  unfold TrapPACUse
  refine lead_bindv ⟨s, gate, rfl, rfl, rfl, rfl⟩ fun t same => ?_
  have passed : ArmFull.assert true "sail-inputs/03-v8_base.sail:21708.86-21708.87" t = .ok () t :=
    rfl
  refine lr_keep same ⟨t, passed, rfl, rfl, rfl, rfl⟩ fun u stable => ?_
  refine lr (x := ThisInstrAddr 64) stable (pcQuery s) fun v afterPC => ?_
  obtain ⟨record, produced, kind, noPa⟩ := pacRecord .Exception_PACTrap v
  refine lr_keep (x := ExceptionSyndrome .Exception_PACTrap) (v := record) afterPC produced fun
      before _ => ?_
  let action : SailM Unit := AArch64_TakeException target record s.regs._PC 0
  change Lead action before _
  exact lead_refl action before _ ⟨record, kind, noPa, rfl⟩

/-- A failed authentication in EL0 hands its actual PAC-fail record to the
ordinary EL1/EL2 route, with the faulting instruction address as the return PC. -/
theorem pacFail_handoff (syndromeBits : BitVec 2) (s : State) (user : Debug.UserCtx s) :
    Lead (AArch64_PACFailException syndromeBits) s (fun next => ∃ record,
      record.exceptype = .Exception_PACFail ∧ record.pavalid = false ∧
      next = AArch64_TakeException (undefTarget (el2Enabled s).1
        ((Register.HCR_EL2.get s.regs).getLsbD 27)) record s.regs._PC 0) := by
  unfold AArch64_PACFailException
  let toEL2 := (el2Enabled s).1 && (Register.HCR_EL2.get s.regs).getLsbD 27
  have route : Keeps (do
    if ← (do
      if ← (do let p ← readReg Register.PSTATE; pure (p.EL == EL0)) then EL2Enabled ()
      else pure false) then
      let h ← readReg Register.HCR_EL2
      pure (_get_HCR_EL2_Type_TGE h == 1#1)
    else pure false : SailM Bool) s toEL2 := by
    simp only [bind_assoc]
    apply kr (same_refl' s) (rq_read_pstate s)
    intro t same
    simp only [user.el0, pure_bind]
    apply kr same (rq_el2Enabled s user.noAArch32Above.2.2)
    intro u stable
    unfold toEL2
    cases enabled : (el2Enabled s).1
    · exact keeps_pure false u
    · simp only [Bool.true_and, ite_true]
      exact kr stable (rq_read_hcr s) fun final _ => by
        rw [hcr_tge_beq]
        exact keeps_pure _ final
  refine lr_keep (v := toEL2) (same_refl' s) ?_ fun t stable => ?_
  · simpa only [bind_assoc, ite_bind_eq, pure_bind] using route
  refine lr (x := ThisInstrAddr 64) stable (pcQuery s) fun atPC afterPC => ?_
  obtain ⟨record, produced, kind, noPa⟩ := pacRecord .Exception_PACFail atPC
  refine lr_keep (x := ExceptionSyndrome .Exception_PACFail) (v := record) afterPC produced fun u
      same => ?_
  refine lr same (rq_read_pstate s) fun before _ => ?_
  have lower : (BitVec.toNat (0#2 : BitVec 2) >b BitVec.toNat EL0) = false := rfl
  simp only [user.el0, lower, Bool.false_eq_true, ite_false]
  let bits : BitVec 25 := Sail.BitVec.updateSubrange
    (Sail.BitVec.updateSubrange record.syndrome 1 0 syndromeBits) 24 2 (Zeros (n := 23))
  let updated : ExceptionRecord := { record with syndrome := bits }
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have targetEq : target = if toEL2 then EL2 else EL1 := undefTarget_eq _ _
  have report (actual : BitVec 2) (h : target = actual) :
      Lead (AArch64_TakeException actual updated s.regs._PC 0) before (fun next => ∃ report,
        report.exceptype = .Exception_PACFail ∧ report.pavalid = false ∧
        next = AArch64_TakeException target report s.regs._PC 0) := by
    apply lead_refl
    exact ⟨updated, kind, noPa, by rw [h]⟩
  cases enabled : toEL2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact report EL1 (by simp only [targetEq, enabled, Bool.false_eq_true, ↓reduceIte])
  · simp only [↓reduceIte]
    exact report EL2 (by simp only [targetEq, enabled, ↓reduceIte])

end IsaWitness.Std.UserView.Decode
end
