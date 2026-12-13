/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTable
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Defs

import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.Forms.Branch

theorem bti_noME {real : Type} [SailReal real] (x : BTI.Fields) (s : State)
    (ready : UserReady BTI.form s) (off : Debug.Off s)
    (taken :
      let t := bumpState 4011 {s with regs := Register.SEE.set BTI.form.seeIndex s.regs}
      TakenBtiEdge
          {t with regs := Register.BTypeCompatible.set (BTI.compatible x.hint t.regs) t.regs}) :
    NoME (__DecodeExecute (real := real) .__A64 (BTI.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t := bumpState 4011 {s with regs := Register.SEE.set BTI.form.seeIndex s.regs}
  let u := {t with regs := Register.BTypeCompatible.set (BTI.compatible x.hint t.regs) t.regs}
  have dispatch := BTI.decode_eq bti real x s.regs._PC.toNat s ready rfl
  have actual : __DecodeA64 (real := real) s.regs._PC.toNat (BTI.encode x) s =
      (EodCases.eodW bti BTI.clearNext).run u := by
    simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs, Prog.run_bump,
      BTI.body] at dispatch
    exact dispatch
  apply decodeProgram_noME (BTI.encode x) s off _ u actual
  refine eodProgram_noME bti BTI.clearNext u rfl taken fun _ => ?_
  have done : BTI.clearNext.run u = .ok ()
      {u with regs := Register.BTypeNext.set 0#2 u.regs} := rfl
  exact ⟨noME_of_ok done, by rw [done]; trivial⟩

open IsaWitness.Std.Forms.System

theorem brk_noME {real : Type} [SailReal real] (x : Brk.Fields) (s : State)
    (ready : UserReady Brk.form s) (off : Debug.Off s)
    (breakpoint :
      let t : State := {s with regs := Register.SEE.set Brk.form.seeIndex s.regs}
      let u := if featureAt t.regs .FEAT_BTI then
        {t with regs := Register.BTypeCompatible.set true t.regs} else t
      NoME (AArch64_SoftwareBreakpoint x.imm16) u ∧
        NoSee (AArch64_SoftwareBreakpoint x.imm16 u)) :
    NoME (__DecodeExecute (real := real) .__A64 (Brk.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Brk.form.seeIndex s.regs}
  have dispatched := Brk.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_noME (Brk.encode x) s off (Brk.body bti x) t dispatched
  have exactCall (u : State) :
      ((callBody Brk.operation).prog x).run u = AArch64_SoftwareBreakpoint x.imm16 u :=
    callBody_run Brk.operation x u
  have split : (Brk.body bti x).run t =
      AArch64_SoftwareBreakpoint x.imm16
        (if bti then {t with regs := Register.BTypeCompatible.set true t.regs} else t) := by
    cases h : bti
    · exact exactCall t
    · change ((callBody Brk.operation).prog x).run
        {t with regs := Register.BTypeCompatible.set true t.regs} = _
      exact exactCall _
  exact outcomes_of_eq split breakpoint

theorem mrs_noME {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs})
    (access :
      let t : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
      NoME (Mrs.access x) t ∧ NoSee (Mrs.access x t))
    (read :
      let t : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
      ∀ u, Mrs.access x t = .ok () u → NoME (Mrs.execute x) u ∧ NoSee (Mrs.execute x u)) :
    NoME (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
  have dispatch := Mrs.fullDecodeEq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_noME (Mrs.encode x) s off (Mrs.fullBody bti x) t dispatch
  apply eodProgram_noME bti (Mrs.fullExec.prog x) t rfl taken
  intro _
  exact outcomes_of_eq (Mrs.fullExec_run x t)
    (sailBind_noME_noSee (Mrs.access x) (fun _ => Mrs.execute x) t access
      (fun v u h => by cases v; exact read u h))

theorem sys_noME {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (ready : UserReady Sys.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Sys.form.seeIndex s.regs})
    (access :
      let t : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      NoME (Sys.access x) t ∧ NoSee (Sys.access x t))
    (execute :
      let t : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      ∀ u, Sys.access x t = .ok () u → NoME (Sys.execute x) u ∧ NoSee (Sys.execute x u)) :
    NoME (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have dispatch := Sys.fullDecodeEq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_noME (Sys.encode x) s off (Sys.fullBody bti x) t dispatch
  apply eodProgram_noME bti (Sys.fullExec.prog x) t rfl taken
  intro _
  exact outcomes_of_eq (Sys.fullExec_run x t)
    (sailBind_noME_noSee (Sys.access x) (fun _ => Sys.execute x) t access
      (fun v u h => by cases v; exact execute u h))


theorem decodeExecute_eq_of_see {real : Type} [SailReal real] (word : BitVec 32) (s t : State)
    (off : Debug.Off s) (name : String)
    (dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s =
      .error (.User (.Error_See name)) t) :
    (__DecodeExecute (real := real) .__A64 word : SailM Unit) s = ExecuteA64 (real := real) word t
        := by
  rw [decodeExecuteA64 real word s (haltedAt_of_off off)]
  unfold decodeRun
  let readThenDecode : SailM Unit := do
    let pc ← readReg Register._PC
    __DecodeA64 (real := real) pc.toNat word
  change sailTryCatch readThenDecode _ s = _
  have exactSee : readThenDecode s = (sailThrow (.Error_See name) : SailM Unit) t := dispatch
  rw [tryCatchAtResult _ exactSee]
  rfl

theorem hint_noME {real : Type} [SailReal real] (x : Hint.Fields) (s : State)
    (ready : UserReady Hint.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (bumpState 4018 {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}))
    (hint : let t := bumpState 4018 {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}
      ∀ op, Hint.kind x.CRm x.op2 = .call op →
        NoME (execute_aarch64_instrs_system_hints op) t ∧
          NoSee (execute_aarch64_instrs_system_hints op t))
    (retry : let t := bumpState 4018 {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}
      ∀ name, Hint.kind x.CRm x.op2 = .see name → NoME (ExecuteA64 (real := real) (Hint.encode x))
          t) :
    NoME (__DecodeExecute (real := real) .__A64 (Hint.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t := bumpState 4018 {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Hint.encode x) : SailM Unit) s =
      (Hint.body bti x).run t := Hint.decode_eq bti real x s.regs._PC.toNat s ready rfl
  have done : NoME (Prog.done.run) t ∧ NoSee (Prog.done.run t) :=
    ⟨noME_of_ok rfl, trivial⟩
  have skipped : NoME Hint.skipped.run t ∧ NoSee (Hint.skipped.run t) :=
    ⟨noME_iff.2 (fun e u h => by cases h; exact ⟨_, rfl⟩), rfl⟩
  cases kind : Hint.kind x.CRm x.op2 with
  | nop =>
    apply decodeProgram_noME (Hint.encode x) s off _ t dispatch
    have checked := eodProgram_noME bti .done t rfl taken (fun _ => done)
    simpa only [Hint.body, kind] using checked
  | call op =>
    apply decodeProgram_noME (Hint.encode x) s off _ t dispatch
    have exec := outcomes_of_eq (Hint.callP_run op t).symm (hint op kind)
    have checked := eodProgram_noME bti (Hint.callP op) t rfl taken (fun _ => exec)
    simpa only [Hint.body, kind] using checked
  | feat f =>
    apply decodeProgram_noME (Hint.encode x) s off _ t dispatch
    cases present : featureAt t.regs f
    · have checked := eodProgram_noME bti Hint.skipped t rfl taken (fun _ => skipped)
      simp only [Hint.body, kind]
      exact outcomes_of_eq (by simp only [Prog.run_test, present, Bool.false_eq_true, ↓reduceIte])
          checked
    · have checked := eodProgram_noME bti .done t rfl taken (fun _ => done)
      simp only [Hint.body, kind]
      exact outcomes_of_eq (by simp only [Prog.run_test, present, ↓reduceIte]) checked
  | see name =>
    have exactSee : (__DecodeA64 (real := real) s.regs._PC.toNat (Hint.encode x) : SailM Unit) s =
        .error (.User (.Error_See name)) t :=
          dispatch.trans (by simp only [Hint.body, kind, Prog.run_raise])
    have routed := decodeExecute_eq_of_see (Hint.encode x) s t off name exactSee
    exact noME_iff.2 fun err final failure =>
      noME_iff.1 (retry name kind) err final (routed.symm.trans failure)
  | unalloc =>
    apply decodeProgram_noME (Hint.encode x) s off _ t dispatch
    have checked := eodProgram_noME bti Hint.skipped t rfl taken (fun _ => skipped)
    simpa only [Hint.body, kind] using checked


end IsaWitness.Std.UserView.Decode
end
