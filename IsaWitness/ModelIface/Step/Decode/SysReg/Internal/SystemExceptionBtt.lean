/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.UdfNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SystemBarrierNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexedMemoryBtt
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemControlNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
    IsaWitness.Std.UserView.Btt
open IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.System IsaWitness.Std.Forms.Branch
namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000
theorem BttAuto.ArmFull.Functions.execute_aarch64_instrs_system_exceptions_runtime_svc
    (imm : BitVec 16) :
    BttKeep (_root_.ArmFull.Functions.execute_aarch64_instrs_system_exceptions_runtime_svc imm) :=
      by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_system_exceptions_runtime_svc
  btt_free

theorem BttAuto.ArmFull.Functions.AArch64_SoftwareBreakpoint (imm : BitVec 16) :
    BttKeep (_root_.ArmFull.Functions.AArch64_SoftwareBreakpoint imm) := by
  unfold _root_.ArmFull.Functions.AArch64_SoftwareBreakpoint
  btt_free


end IsaWitness.Std.UserView.Btt

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem dmb_btt {real : Type} [SailReal real] (x : Dmb.Fields) (s : State)
    (ready : UserReady Dmb.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [4096, 4097] {s with regs := Register.SEE.set Dmb.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Dmb.encode x)) s := by
  let body (x : Dmb.Fields) :=
    execute_aarch64_instrs_system_barriers_dmb (dmbParts x.crm).1 (dmbParts x.crm).2
  apply btt_of_bti_source (body := body) x s ready step
    (Dmb.decode_eq real x _ s (BtiStep.ready_see Dmb.form s ready)) ?_ ?_
    taken
  · dsimp only
    intro _
    obtain ⟨t, normal⟩ := dmb_execute_returns x
      (BtiStep.bumpsState [4096,4097] {s with regs := Register.SEE.set Dmb.form.seeIndex s.regs})
    change NoSee (execute_aarch64_instrs_system_barriers_dmb _ _ _)
    rw [normal]
    trivial
  · apply of_frame
    intro t
    rfl

open Forms.System.Udf in
theorem udf_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set form.seeIndex s.regs}) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  let undefined : SailM Unit := sailThrow (.Error_Undefined ())
  let bti := featureAt s.regs .FEAT_BTI
  have decoded : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))).run after :=
    decode_eq bti real x _ s ready rfl
  have split : EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => undefined) after =
      (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))).run after :=
    EodCases.eod_bind bti undefined _ after rfl ready.aarch64 ready.aa64el0 rfl
  exact btt_of_bti_source (body := fun _ => undefined) (sites := []) x s ready step
    (decoded.trans split.symm) (fun _ => rfl) (of_frame _ (fun _ => rfl))
    taken

open Forms.System.Svc in
theorem svc_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set form.seeIndex s.regs})
    (entry : let after := {s with regs := Register.SEE.set form.seeIndex s.regs}
      ∃ final, execute_aarch64_instrs_system_exceptions_runtime_svc x.imm16 after =
        .error (.User (.Error_ExceptionTaken ())) final) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body (y : Fields) := execute_aarch64_instrs_system_exceptions_runtime_svc y.imm16
  obtain ⟨final, result⟩ := entry
  have clean : NoSee (body x {s with regs := Register.SEE.set form.seeIndex s.regs}) := by
    dsimp only [body]
    rw [result]
    rfl
  exact btt_of_bti_source (body := body) x s ready step
    (decode_eq real x s.regs._PC.toNat s (BtiStep.ready_see form s ready))
    (fun _ => clean)
    (BttAuto.ArmFull.Functions.execute_aarch64_instrs_system_exceptions_runtime_svc x.imm16) taken

theorem brk_btt {real : Type} [SailReal real] (x : Brk.Fields) (s : State)
    (ready : UserReady Brk.form s) (step : StepReady s)
    (clean : let t := {s with regs := Register.SEE.set Brk.form.seeIndex s.regs}
      let u := if featureAt t.regs .FEAT_BTI then
        {t with regs := Register.BTypeCompatible.set true t.regs} else t
      NoSee (AArch64_SoftwareBreakpoint x.imm16 u)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Brk.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Brk.form.seeIndex s.regs}
  let u := if bti then {t with regs := Register.BTypeCompatible.set true t.regs} else t
  have dispatched := Brk.decode_eq bti real x s.regs._PC.toNat s ready rfl
  have exactCall (v : State) :
      ((callBody Brk.operation).prog x).run v = AArch64_SoftwareBreakpoint x.imm16 v :=
    callBody_run Brk.operation x v
  have split : (Brk.body bti x).run t = AArch64_SoftwareBreakpoint x.imm16 u := by
    dsimp only [u]
    cases bti
    · exact exactCall t
    · exact exactCall _
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (Brk.encode x) s =
      AArch64_SoftwareBreakpoint x.imm16 u := dispatched.trans split
  have ran := (decodeExecute_eq_of_noSee (Brk.encode x) s step.off (dispatch.symm ▸ clean)).trans
      dispatch
  have stable : BttNotReset u.regs := by
    dsimp only [u]
    split <;> exact step.btt
  intro _
  rw [ran]
  exact toKeeps (BttAuto.ArmFull.Functions.AArch64_SoftwareBreakpoint x.imm16) u stable

end IsaWitness.Std.UserView.Decode
end
