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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! The exact WFE/WFI syndrome and routed exception-entry handoff for EL0. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception.Drive (Same)

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def wfxType (waitForEvent : Bool) : WFxType :=
  if waitForEvent then .WFxType_WFE else .WFxType_WFI

theorem wfxTrap_handoff (event : Bool) (target : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (higher : target ≠ EL0) :
    Lead (AArch64_WFxTrap (wfxType event) target) s (fun action => ∃ record el,
      ((el = EL2 ∧ el2At s.regs = true) ∨ el = target) ∧
      record.exceptype = .Exception_WFxTrap ∧ record.ipavalid = false ∧ record.pavalid = false ∧
      action = AArch64_TakeException el record s.regs._PC 0) := by
  have recordRun : ∃ record u, ExceptionSyndrome .Exception_WFxTrap s = .ok record u ∧
      Same s u ∧ record.exceptype = .Exception_WFxTrap ∧
      record.ipavalid = false ∧ record.pavalid = false :=
    ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨record, u, syndrome, same, kind, noIpa, noPa⟩ := recordRun
  let t := bumpState 726 (bumpState 725 u)
  obtain ⟨c, cOut⟩ := undef_pure (.bits 4) trivial (nextLabel 725 u) (bumpState 725 u)
  obtain ⟨synd, syndOut⟩ := undef_pure (.bits 5) trivial (nextLabel 726 (bumpState 725 u)) t
  have cRaw : undefined_bitvector_at (nextLabel 725 u) 4 (bumpState 725 u) =
      .ok c (bumpState 725 u) := cOut
  have syndRaw : undefined_bitvector_at (nextLabel 726 (bumpState 725 u)) 5 t =
      .ok synd t := syndOut
  let condition := Sail.BitVec.updateSubrange (BitVec.update synd 4 (Bit 1#1)) 3 0 0b1110#4
  have tRegs : t.regs = s.regs := same.1
  have conditionOut : ConditionSyndrome () u = .ok condition t := by
    have a64 := usingAArch32_run t (tRegs.symm ▸ cfg.aarch64) (tRegs.symm ▸ cfg.aa64el0)
    have tDef : bumpState 726 (bumpState 725 u) = t := rfl
    simp only [ConditionSyndrome, Bind.bind, EStateM.bind, occLabel_run, cRaw, tDef,
      syndRaw, a64, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, condition]
  let reported := {record with syndrome := (Sail.BitVec.updateSubrange
    (Sail.BitVec.updateSubrange record.syndrome 24 20 condition) 1 0
    (if event then 1#2 else 0#2))}
  have limit : (target.toNat >b (0#2 : BitVec 2).toNat) = true := by
    have nz : target.toNat ≠ 0 := fun h => higher (BitVec.eq_of_toNat_eq h)
    change decide (0 < target.toNat) = true
    exact decide_eq_true (Nat.pos_of_ne_zero nz)
  have tgeDef (v : State) : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get v.regs) == 1#1) =
      hcrTge v.regs := rfl
  have baseSame : Same s t := same
  let route := target == EL1
  let before := if route then BtiStep.bumpsState (el2Sites s.regs) t else t
  let el := if route && el2At s.regs && hcrTge s.regs then EL2 else target
  have allowed : (el = EL2 ∧ el2At s.regs = true) ∨ el = target := by
    by_cases redirected : (route && el2At s.regs && hcrTge s.regs) = true
    · have both := redirected
      simp only [Bool.and_eq_true] at both
      exact .inl ⟨ite_eq_left redirected, both.1.2⟩
    · exact .inr (ite_eq_right redirected)
  have frame : Same s before := by
    cases p : route
    · simpa only [before, p, Bool.false_eq_true, ↓reduceIte] using baseSame
    · have sameBumps (sites : List Nat) (v : State) : Same v (BtiStep.bumpsState sites v) := by
        induction sites generalizing v with
        | nil => exact ⟨rfl, rfl, rfl, rfl⟩
        | cons site sites ih => exact ih (bumpState site v)
      have bumped := sameBumps (el2Sites s.regs) t
      have joined : Same s (BtiStep.bumpsState (el2Sites s.regs) t) :=
        ⟨bumped.1.trans same.1, bumped.2.1.trans same.2.1, bumped.2.2.1.trans same.2.2.1,
          bumped.2.2.2.trans same.2.2.2⟩
      simpa only [before, p, ↓reduceIte] using joined
  refine ⟨_, before, ⟨reported, el, allowed, kind, noIpa, noPa, rfl⟩, frame, ?_⟩
  have query := el2Query_run t (tRegs.symm ▸ cfg.noAArch32Above) (tRegs.symm ▸ cfg.aa64el0)
  change EL2Enabled () t = .ok (el2At t.regs) (BtiStep.bumpsState (el2Sites t.regs) t) at query
  rw [tRegs] at query
  have assertOK : (BitVec.toNat target >b BitVec.toNat (Register.PSTATE.get s.regs).EL) = true := by
      rw [pstate_get, cfg.el0]; exact limit
  have pc := thisInstrAddr_run s
  cases ev : event <;> cases routed : target == EL1 <;>
    cases enabled : el2At s.regs <;> cases tge : hcrTge s.regs <;>
    simp only [AArch64_WFxTrap, Bind.bind, EStateM.bind, PreSail.readReg_apply, assertOK,
      ArmFull.assert, PreSail.assert, ↓reduceIte, pure, EStateM.pure, pc, syndrome, conditionOut,
          wfxType, ev,
      Bool.false_eq_true, routed, query, BtiStep.bumpsState_regs, tRegs, enabled, tgeDef, tge,
      before, el, route, reported, Bool.false_and, Bool.true_and] <;> rfl


end IsaWitness.Std.UserView.Decode
end
