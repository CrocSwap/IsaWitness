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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.ScalarFP
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

theorem same_of_bumps (first last : List Nat) (s : State) :
    Same s (BtiStep.bumpsState last (BtiStep.bumpsState first s)) := by
  have preserves (sites : List Nat) (t : State) : Same t (BtiStep.bumpsState sites t) := by
    induction sites generalizing t with
    | nil => exact ⟨rfl, rfl, rfl, rfl⟩
    | cons k ks ih => exact ih (bumpState k t)
  have a := preserves first s
  have b := preserves last (BtiStep.bumpsState first s)
  exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩


private theorem softwareBreakpointRecord (s : State) :
    ∃ record t, ExceptionSyndrome .Exception_SoftwareBreakpoint s = .ok record t ∧
      Same s t ∧ record.exceptype = .Exception_SoftwareBreakpoint ∧
      record.ipavalid = false ∧ record.pavalid = false :=
  ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

def breakpointTarget (r : Regs) : BitVec 2 :=
  if el2At r && (hcrTge r || ((_get_MDCR_EL2_Type_TDE (Register.MDCR_EL2.get r)) == 1#1))
  then EL2 else EL1

theorem softwareBreakpoint_handoff (immediate : BitVec 16) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    Lead (AArch64_SoftwareBreakpoint immediate) s (fun action => ∃ record,
      record.exceptype = .Exception_SoftwareBreakpoint ∧ record.ipavalid = false ∧
      record.pavalid = false ∧
      action = AArch64_TakeException (breakpointTarget s.regs) record s.regs._PC 0) := by
  let before := BtiStep.bumpsState (el2Sites s.regs) s
  have same : before.regs = s.regs := BtiStep.bumpsState_regs _ _
  have preserves (sites : List Nat) (t : State) : Same t (BtiStep.bumpsState sites t) := by
    induction sites generalizing t with
    | nil => exact ⟨rfl, rfl, rfl, rfl⟩
    | cons k ks ih => exact ih (bumpState k t)
  have frame : Same s before := preserves _ _
  have el2 := el2Query_run s cfg.noAArch32Above cfg.aa64el0
  obtain ⟨record, actual, syndrome, recordFrame, kind, noIpa, noPa⟩ :=
    softwareBreakpointRecord before
  let reported :=
      {record with syndrome := Sail.BitVec.updateSubrange record.syndrome 15 0 immediate}
  let entry := AArch64_TakeException (breakpointTarget s.regs) reported s.regs._PC 0
  refine ⟨entry, actual, ⟨reported, kind, noIpa, noPa, rfl⟩, ⟨recordFrame.1.trans frame.1, recordFrame.2.1.trans frame.2.1,
    recordFrame.2.2.1.trans frame.2.2.1, recordFrame.2.2.2.trans frame.2.2.2⟩, ?_⟩
  have syndromeAt : ExceptionSyndrome .Exception_SoftwareBreakpoint
      (BtiStep.bumpsState (el2Sites s.regs) s) = .ok record actual := syndrome
  have bumpedRegs : (BtiStep.bumpsState (el2Sites s.regs) s).regs = s.regs := same
  have pc (t : State) := thisInstrAddr_run t
  have lower : (BitVec.toNat (0#2) >b BitVec.toNat EL1) = false := rfl
  have regs : actual.regs = s.regs := recordFrame.1.trans same
  have tgeDef : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) = hcrTge s.regs := rfl
  have zeroEL : ((0#2 : BitVec 2) == EL0) = true := rfl
  cases enabled : el2At s.regs <;> cases tge : hcrTge s.regs <;>
    simp only [AArch64_SoftwareBreakpoint, Bind.bind, EStateM.bind, EStateM.pure,
      PreSail.readReg_apply, pstate_get, cfg.el0, el2, pc, bumpedRegs, regs, syndromeAt, pure,
      zeroEL, ↓reduceIte, Bool.false_eq_true, lower,
      breakpointTarget, entry, reported, enabled, tgeDef, tge, Bool.false_and, Bool.true_and,
      Bool.false_or, Bool.true_or] <;> (try rfl)
  split <;> rfl


theorem fpTrappedException_handoff (isAse : Bool) (accumulated : BitVec 8) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    Lead (AArch64_FPTrappedException isAse accumulated) s (fun action => ∃ record,
      record.exceptype = .Exception_FPTrappedException ∧ record.ipavalid = false ∧
      record.pavalid = false ∧
      action = AArch64_TakeException (if el2At s.regs && hcrTge s.regs then EL2 else EL1)
        record s.regs._PC 0) := by
  let a := bumpState 721 s
  let b := bumpState 137 a
  let c := bumpState 6 b
  let d := bumpState 6 c
  let t := BtiStep.bumpsState (el2Sites d.regs) d
  obtain ⟨seed, seedDraw⟩ := undef_pure (.model .«ExceptionRecord») (by intro l u; exact ⟨_, rfl⟩)
    (nextLabel 721 s) a
  obtain ⟨space, spaceDraw⟩ := undef_pure (.model .«PASpace») (by intro l u; exact ⟨_, rfl⟩)
    (nextLabel 137 a) b
  obtain ⟨physical, physicalDraw⟩ := undef_pure (.bits 56) trivial (nextLabel 6 b) c
  obtain ⟨unknown, unknownDraw⟩ := undef_pure (.bits 3) trivial (nextLabel 6 c) d
  let record := trapSyndrome (fpRecord seed space physical) unknown accumulated
  let target := if el2At s.regs && hcrTge s.regs then EL2 else EL1
  let entry := AArch64_TakeException target record s.regs._PC 0
  have same : Same s t := same_of_bumps [721, 137, 6, 6] (el2Sites d.regs) s
  refine ⟨entry, t, ⟨record, rfl, rfl, rfl, rfl⟩, same, ?_⟩
  have exactCall (el : BitVec 2) : (take el record).run t =
      AArch64_TakeException el record s.regs._PC 0 t := by
    obtain ⟨e, final, taken⟩ := (ae_take el record t.regs._PC 0).err t
    rw [← same.1]
    simp only [take, Prog.run_call, Call.run, Exc.run, taken]
  have aDef : bumpState 721 s = a := rfl
  have bDef : bumpState 137 a = b := rfl
  have cDef : bumpState 6 b = c := rfl
  have dDef : bumpState 6 c = d := rfl
  rw [trapProgram_run isAse accumulated s cfg]
  simp only [trapProgram, Prog.run_choose, aDef, bDef, cDef, dDef, seedDraw, spaceDraw,
    physicalDraw, unknownDraw]
  change (enter record).run d = entry t
  have dRegs : d.regs = s.regs := rfl
  have tDef : BtiStep.bumpsState (el2Sites s.regs) d = t := rfl
  cases enabled : el2At s.regs <;> cases tge : hcrTge s.regs <;>
    simp only [enter, askEL2_run, dRegs, tDef, enabled, tge, testRegs, Prog.run_test,
      same.1, Bool.false_eq_true, ↓reduceIte, exactCall, entry, target, Bool.false_and,
          Bool.true_and]



private theorem accessRoute (target : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    let a := bumpState 1709 s
    let t := if target = EL1 then BtiStep.bumpsState (el2Sites s.regs) a else a
    Same s t ∧
      AArch64_AdvSIMDFPAccessTrap target s =
        (if target = EL1 ∧ el2At s.regs = true ∧ hcrTge s.regs = true then
          (do let r ← ExceptionSyndrome .Exception_Uncategorized
              AArch64_TakeException EL2 r s.regs._PC 0 : SailM Unit) t
        else
          (do let r ← ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap
              let condition ← ConditionSyndrome ()
              AArch64_TakeException target
                {r with syndrome := Sail.BitVec.updateSubrange r.syndrome 24 20 condition}
                s.regs._PC 0 : SailM Unit) t) := by
  dsimp only
  let a := bumpState 1709 s
  have ignored : ∃ seed, undefined_ExceptionRecord (nextLabel 1709 s) () a = .ok seed a := ⟨_,rfl⟩
  obtain ⟨seed, actual⟩ := ignored
  have query := el2Query_run a cfg.noAArch32Above cfg.aa64el0
  have aRegs : a.regs = s.regs := rfl
  have pc := thisInstrAddr_run s
  have tgeDef (u : State) : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 1#1) =
      hcrTge u.regs := rfl
  have aDef : bumpState 1709 s = a := rfl
  by_cases el1 : target = EL1
  · subst target
    have same : Same s (BtiStep.bumpsState (el2Sites s.regs) a) := same_of_bumps [1709] _ s
    refine ⟨by simpa only [ite_true] using same, ?_⟩
    cases enabled : el2At s.regs <;> cases tge : hcrTge s.regs <;>
      simp only [AArch64_AdvSIMDFPAccessTrap, Bind.bind, EStateM.bind, pc, occLabel_run,
        aDef, actual, beq_self_eq_true, ↓reduceIte, query, aRegs, enabled, tgeDef, tge,
        PreSail.readReg_apply, BtiStep.bumpsState_regs, pure, EStateM.pure,
        Bool.false_eq_true, and_true, and_false] <;> rfl
  · have same : Same s a := ⟨rfl, rfl, rfl, rfl⟩
    have notEl1 : (target == EL1) = false := beq_eq_false_iff_ne.2 el1
    refine ⟨by simpa only [el1, ite_false] using same, ?_⟩
    simp only [AArch64_AdvSIMDFPAccessTrap, Bind.bind, EStateM.bind, pc, occLabel_run,
      aDef, actual, notEl1, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, el1, false_and]
    rfl

theorem fpAccessTrap_handoff (target : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    Lead (AArch64_AdvSIMDFPAccessTrap target) s
        (fun action => ∃ (record : ExceptionRecord) (el : BitVec 2),
      ((el = EL2 ∧ el2At s.regs = true ∧ record.exceptype = .Exception_Uncategorized) ∨
        (el = target ∧ record.exceptype = .Exception_AdvSIMDFPAccessTrap)) ∧
      record.ipavalid = false ∧ record.pavalid = false ∧
      action = AArch64_TakeException el record s.regs._PC 0) := by
  let a := bumpState 1709 s
  let t := if target = EL1 then BtiStep.bumpsState (el2Sites s.regs) a else a
  obtain ⟨hSame, actual⟩ := accessRoute target s cfg
  by_cases routed : target = EL1 ∧ el2At s.regs = true ∧ hcrTge s.regs = true
  · have out : ∃ record u, ExceptionSyndrome .Exception_Uncategorized t = .ok record u ∧
        Same t u ∧ record.exceptype = .Exception_Uncategorized ∧ record.ipavalid = false ∧
        record.pavalid = false := ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    obtain ⟨record, u, hOut, same, kind, noIpa, noPa⟩ := out
    have frame : Same s u := ⟨same.1.trans hSame.1, same.2.1.trans hSame.2.1,
      same.2.2.1.trans hSame.2.2.1, same.2.2.2.trans hSame.2.2.2⟩
    refine ⟨_, u, ⟨record, EL2, .inl ⟨rfl, routed.2.1, kind⟩, noIpa, noPa, rfl⟩, frame, ?_⟩
    have call : AArch64_AdvSIMDFPAccessTrap target s =
        (do let r ← ExceptionSyndrome .Exception_Uncategorized
            AArch64_TakeException EL2 r s.regs._PC 0 : SailM Unit) t := by
      rw [ite_eq_left routed] at actual
      exact actual
    exact call.trans (by simp only [bind, EStateM.bind, hOut])
  · have out : ∃ record u, ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap t = .ok record u ∧
        Same t u ∧ record.exceptype = .Exception_AdvSIMDFPAccessTrap ∧ record.ipavalid = false ∧
        record.pavalid = false := ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    obtain ⟨record, u, hOut, same, kind, noIpa, noPa⟩ := out
    let final := bumpState 726 (bumpState 725 u)
    have cfgFinal : ReadyBtiStep.ExecutionConfig final.regs := (same.1.trans hSame.1).symm ▸ cfg
    obtain ⟨c, cOut⟩ := undef_pure (.bits 4) trivial (nextLabel 725 u) (bumpState 725 u)
    obtain ⟨synd, syndOut⟩ := undef_pure (.bits 5) trivial (nextLabel 726 (bumpState 725 u)) final
    have cRaw : undefined_bitvector_at (nextLabel 725 u) 4 (bumpState 725 u) =
        .ok c (bumpState 725 u) := cOut
    have syndRaw : undefined_bitvector_at (nextLabel 726 (bumpState 725 u)) 5 final =
        .ok synd final := syndOut
    let condition := Sail.BitVec.updateSubrange (BitVec.update synd 4 (Bit 1#1)) 3 0 0b1110#4
    have conditionOut : ConditionSyndrome () u = .ok condition final := by
      have a64 := usingAArch32_run final cfgFinal.aarch64 cfgFinal.aa64el0
      have finalDef : bumpState 726 (bumpState 725 u) = final := rfl
      simp only [ConditionSyndrome, Bind.bind, EStateM.bind, occLabel_run, cRaw, finalDef,
        syndRaw, a64, Bool.false_eq_true, ↓reduceIte,
        pure, EStateM.pure, condition]
    have frame : Same s final := ⟨same.1.trans hSame.1, same.2.1.trans hSame.2.1,
      same.2.2.1.trans hSame.2.2.1, same.2.2.2.trans hSame.2.2.2⟩
    let reported :=
        {record with syndrome := Sail.BitVec.updateSubrange record.syndrome 24 20 condition}
    refine ⟨_, final, ⟨reported, target, .inr ⟨rfl, kind⟩, noIpa, noPa, rfl⟩, frame, ?_⟩
    have call : AArch64_AdvSIMDFPAccessTrap target s =
        (do let r ← ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap
            let c ← ConditionSyndrome ()
            AArch64_TakeException target
              {r with syndrome := Sail.BitVec.updateSubrange r.syndrome 24 20 c} s.regs._PC 0 :
                  SailM Unit) t := by
      rw [ite_eq_right routed] at actual
      exact actual
    exact call.trans (by simp only [bind, EStateM.bind, hOut, conditionOut, reported])



theorem fpProcessException_handoff_or_sticky (except : FPExc) (ctrl : BitVec 64) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (∃ t, FPProcessException except ctrl s = .ok () t ∧
      t.regs = {s.regs with FPSR := t.regs.FPSR} ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events =
          s.events) ∨
    Lead (FPProcessException except ctrl) s (fun action => ∃ record,
      record.exceptype = .Exception_FPTrappedException ∧ record.ipavalid = false ∧
      record.pavalid = false ∧
      action = AArch64_TakeException (if el2At s.regs && hcrTge s.regs then EL2 else EL1)
        record s.regs._PC 0) := by
  let t := bumpState 890 s
  let plan := exceptionPlan except ctrl t.regs
  let u := BtiStep.bumpsState plan.2 t
  have sameU : Same s u := same_of_bumps [890] plan.2 s
  have cfgU : ReadyBtiStep.ExecutionConfig u.regs := sameU.1 ▸ cfg
  have control : shouldTrap except ctrl t = .ok plan.1 u := shouldTrap_run except ctrl t cfg
  obtain ⟨bit, draw⟩ := undef_pure .bool trivial (nextLabel 890 s) t
  have exactDraw : undefined_bool_at (nextLabel 890 s) () t = .ok bit t := draw
  have tDef : bumpState 890 s = t := rfl
  have model : FPProcessException except ctrl s =
      (if plan.1 then IsaWitness.Std.Forms.ScalarFP.signal except else stickyModel except) u := by
    simp only [processModel_eq, processModel, Bind.bind, EStateM.bind, occLabel_run, tDef,
      exactDraw, control]
  cases takeException : plan.1
  · left
    let v := {u with regs := setCumulative except u.regs}
    have sticky : stickyModel except u = .ok () v := by
      have after := setFlag_run except u cfgU .done
      simp only [EStateM.bind, setFlag, Prog.run_setRegs, Prog.run_done] at after
      cases h : stickyModel except u with
      | ok a t =>
        cases a
        rw [h] at after
        exact after
      | error e t =>
        rw [h] at after
        cases after
    refine ⟨v, model.trans (by simp only [takeException, Bool.false_eq_true, ↓reduceIte, sticky]),
            ?_,
      sameU.2.1, sameU.2.2.1, sameU.2.2.2⟩
    simp only [v, setCumulative, sameU.1]
  · right
    let v := bumpState 6 u
    let w := bumpState 8 v
    have frame : Same s w := by
      exact sameU
    obtain ⟨accumulated, acc⟩ := undef_pure (.bits 8) trivial (nextLabel 6 u) v
    obtain ⟨ase, aseDraw⟩ := undef_pure .bool trivial (nextLabel 8 v) w
    have accumulatedRun : GetAccumulatedFPExceptions () u = .ok accumulated v :=
      (unknownBits_run 8 u).trans acc
    have rawAse : undefined_bool_at (nextLabel 8 v) () w = .ok ase w := aseDraw
    have aseRun : IsASEInstruction () v = .ok ase w := by
      simp only [IsASEInstruction, __UNKNOWN_boolean, Bind.bind, EStateM.bind, occLabel_run,
        show bumpState 8 v = w from rfl, rawAse]
    let accumulatedActual := BitVec.update accumulated (cumulativeBit except) (Bit 1#1)
    have signalRun : IsaWitness.Std.Forms.ScalarFP.signal except u = AArch64_FPTrappedException ase
        accumulatedActual w :=
      by
      have a64 : UsingAArch32 () v = .ok false v := usingAArch32_run v cfgU.aarch64 cfgU.aa64el0
      simp only [IsaWitness.Std.Forms.ScalarFP.signal, Bind.bind, EStateM.bind, accumulatedRun,
                 trappingSupported_run, a64,
        Bool.false_eq_true, ↓reduceIte, aseRun, accumulatedActual]
    obtain ⟨_, before, ⟨record, kind, noIpa, noPa, rfl⟩, within, exactRoute⟩ :=
      fpTrappedException_handoff ase accumulatedActual w (frame.1 ▸ cfg)
    have same : Same s before := ⟨within.1.trans frame.1, within.2.1.trans frame.2.1,
      within.2.2.1.trans frame.2.2.1, within.2.2.2.trans frame.2.2.2⟩
    have call : FPProcessException except ctrl s =
          AArch64_TakeException (if el2At s.regs && hcrTge s.regs then EL2 else EL1)
            record s.regs._PC 0 before := by
      have route := exactRoute
      rw [frame.1] at route
      have selected :
          (if plan.1 then IsaWitness.Std.Forms.ScalarFP.signal except else stickyModel except) u =
          AArch64_FPTrappedException ase accumulatedActual w := by
        simp only [takeException, ↓reduceIte, signalRun]
      exact model.trans (selected.trans route)
    exact ⟨_, before, ⟨record, kind, noIpa, noPa, rfl⟩, same, call⟩



/-- A normal FP exception-processing result may update FPSR and consumes the
model's exact draw sites. All other registers are preserved. -/
theorem fpProcessException_success_regs (except : FPExc) (ctrl : BitVec 64) (s t : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (out : FPProcessException except ctrl s = .ok () t)
        :
    t.regs = {s.regs with FPSR := t.regs.FPSR} := by
  rcases fpProcessException_handoff_or_sticky except ctrl s cfg with normal | entry
  · obtain ⟨u, actual, regs, _⟩ := normal
    rw [out] at actual
    cases actual
    exact regs
  · obtain ⟨_, before, ⟨record, _, _, _, rfl⟩, _, actual⟩ := entry
    have obtained :=
      (ae_take (if el2At s.regs && hcrTge s.regs then EL2 else EL1) record s.regs._PC 0).err before
    obtain ⟨err, final, failed⟩ := obtained
    rw [out, failed] at actual
    cases actual


end IsaWitness.Std.UserView.Decode
end
