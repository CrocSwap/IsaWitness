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
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEndRoute
public import IsaWitness.ModelIface.Step.Cycle.Internal.ThisInstrA64
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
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
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

source_success_projection_frame ssAdvance_memory : SSAdvance ()
  using (fun s : State => (s.mem, s.tags, s.events))

private theorem ssAdvance_keeps_el0 (s : State) (user : Debug.UserCtx s)
    (nonSecure : NonSecureCycle s.regs)
    (off : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) :
    Keeps (SSAdvance ()) s () := by
  obtain ⟨noRme, has3, ns⟩ := nonSecure
  have below : s.regs.PSTATE.EL ≠ EL3 := by rw [user.el0]; decide
  have el2 (h : s.regs.PSTATE.EL = EL2) : SimdAccess.el2At s.regs = true := by
    rw [user.el0] at h
    cases h
  obtain ⟨v, after, advanced, regs⟩ := CycleEndRoute.ssAdvance_off s noRme has3 ns
    user.noAArch32Above user.aa64el0 below el2 off
  cases v
  have framed := ssAdvance_memory s () after advanced
  exact ⟨after, advanced, regs, congrArg (·.1) framed, congrArg (·.2.1) framed,
         congrArg (·.2.2) framed⟩

private theorem svc_record (s : State) :
    ∃ r : ExceptionRecord, Keeps (ExceptionSyndrome .Exception_SupervisorCall) s r ∧
      r.exceptype = .Exception_SupervisorCall ∧ r.pavalid = false :=
  ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The ordinary SVC path enters at its literal EL1/EL2 route with the real
syndrome, physical-address-valid flag and PC plus four. -/
theorem svc_handoff_with_record (imm : BitVec 16) (s : State)
    (user : Debug.UserCtx s) (encoding : ThisInstrA64 s.regs)
    (nonSecure : NonSecureCycle s.regs)
    (off : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) :
    Lead (AArch64_CallSupervisor imm) s (fun next => ∃ record : ExceptionRecord,
      record.exceptype = .Exception_SupervisorCall ∧ record.pavalid = false ∧
      next = AArch64_TakeException (undefTarget (el2Enabled s).1
        ((Register.HCR_EL2.get s.regs).getLsbD 27)) record (s.regs._PC + 4) 0) := by
  have mode : UsingAArch32 () s = .ok false s :=
    usingAArch32_false s user.aarch64 (by simp [user.aa64el0])
  unfold AArch64_CallSupervisor
  refine lead_bindv ⟨s, mode, rfl, rfl, rfl, rfl⟩ fun t1 s1 => ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  have advanced : Keeps (SSAdvance ()) t1 () :=
    ssAdvance_keeps_el0 t1 (userCtx_congr user s1.1)
      (s1.1 ▸ nonSecure) (s1.1 ▸ off)
  refine lr_keep s1 advanced fun t2 s2 => ?_
  let toEL2 := (el2Enabled s).1 && (Register.HCR_EL2.get s.regs).getLsbD 27
  have routeValue : Keeps (do
      if ← (do
        if ← (do let p ← readReg Register.PSTATE; pure (p.EL == EL0)) then
          EL2Enabled ()
        else pure false) then
        let h ← readReg Register.HCR_EL2
        pure (_get_HCR_EL2_Type_TGE h == 1#1)
      else pure false : SailM Bool) t2 toEL2 := by
    simp only [bind_assoc]
    apply kr s2 (rq_read_pstate s)
    intro t stable
    simp only [user.el0, pure_bind]
    apply kr stable (rq_el2Enabled s user.noAArch32Above.2.2)
    intro u stableU
    unfold toEL2
    cases enabled : (el2Enabled s).1
    · exact keeps_pure false u
    · simp only [Bool.true_and, ite_true]
      exact kr stableU (rq_read_hcr s) fun final _ => by
        rw [hcr_tge_beq]
        exact keeps_pure _ final
  refine lr_keep (v := toEL2) s2 ?_ fun t3 s3 => ?_
  · simpa only [bind_assoc, ite_bind_eq, pure_bind, Bool.false_eq_true, ↓reduceIte] using routeValue
  have ret := nextInstrAddr_keeps t3 (by rw [s3.1]; exact encoding.not_t16)
  have pc : t3.regs._PC + 4 = s.regs._PC + 4 := by rw [s3.1]
  rw [pc] at ret
  refine lr_keep s3 ret fun t4 s4 => ?_
  obtain ⟨record, syndrome, kind, noPa⟩ := svc_record t4
  refine lr_keep s4 syndrome fun t5 s5 => ?_
  refine lr s5 (rq_read_pstate s) fun ready _ => ?_
  have lower : (BitVec.toNat (0#2 : BitVec 2) >b BitVec.toNat EL1) = false := rfl
  simp only [user.el0, lower, Bool.false_eq_true, ite_false]
  let updated := {record with syndrome := Sail.BitVec.updateSubrange record.syndrome 15 0 imm}
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have targetEq : target = if toEL2 then EL2 else EL1 := undefTarget_eq _ _
  cases route : toEL2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have is1 : target = EL1 := by simp only [targetEq, route, Bool.false_eq_true, ↓reduceIte]
    exact lead_refl _ ready _ ⟨updated, kind, noPa, by
      have fixed : undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27) = EL1 :=
        is1
      rw [fixed]
      rfl⟩
  · simp only [↓reduceIte]
    have is2 : target = EL2 := by simp only [targetEq, route, ↓reduceIte]
    exact lead_refl _ ready _ ⟨updated, kind, noPa, by
      have fixed : undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27) = EL2 :=
        is2
      rw [fixed]
      rfl⟩

end IsaWitness.Std.UserView.Decode
end
