/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C1Dispatch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.EndOfDecode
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Step.Supply.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.Regime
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.Shims

/-!
# C1: an EL0 `MRS` of a feature-ID register takes the EC 0x18 trap

`AArch64_SysRegRead 3 0 0 CRm op2 Rt` draws its two oracle values, reads `Xt`, dispatches on the
    encoding, and
post-processes. At the feature-ID encodings at EL0 the dispatched handler ends in the exception
    entry
(`autoGen_lead`), which never returns normally, so the whole read ends in that entry's result.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

@[expose] public section

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- The outer read with its feature-ID prechecks reduced: two draws, the `Xt` read, the handler, a
    tail. -/
private def withTail (rt : BitVec 5) (body : BitVec 2 → SailM Unit)
    (tail : Int → Int → BitVec 64 → SailME Unit Unit) : SailM Unit :=
  SailME.run do
    let i ← ((do undefined_int_at (← occLabel 2895) ()) : SailME Unit Int)
    let n ← ((do undefined_int_at (← occLabel 2896) ()) : SailME Unit Int)
    let temp ← (X_read rt.toNat 64 : SailM (BitVec 64))
    let pst ← readReg Register.PSTATE
    body pst.EL
    tail i n temp

/-- Any error of the handler is the error of the whole read (as `MrsRead.withTail_error`, for every
    error). -/
private theorem withTail_error (rt : BitVec 5) (body : BitVec 2 → SailM Unit)
    (tail : Int → Int → BitVec 64 → SailME Unit Unit) (s finish : State) (err : Error exception)
    (stops : body s.regs.PSTATE.EL (skipState [2895,2896] s) = .error err finish) :
    withTail rt body tail s = .error err finish := by
  simp only [withTail, SailME.run, PreSail.PreSailME.run, liftM, monadLift, MonadLift.monadLift,
    ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, Bind.bind, ExceptT.bind,
    ExceptT.bindCont, EStateM.map,
    EStateM.bind, PreSail.readReg_apply, occLabel_run, PreSail.undefined_int_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    Regs.x_read64_total_spec _ _ rt.isLt]
  have hregs : (bumpState 2896 (bumpState 2895 s)).regs = s.regs := rfl
  rw [hregs, IsaWitness.Std.pstate_get]
  have hskip : bumpState 2896 (bumpState 2895 s) = skipState [2895, 2896] s := rfl
  rw [hskip, stops]

private theorem sysRegRead_error (crm op2 : Int) (rt : BitVec 5) (s finish : State)
    (err : Error exception)
    (stops : AArch64_AutoGen_SysRegRead s.regs.PSTATE.EL (integer_subrange 3 1 0) (integer_subrange
        0 2 0)
      (integer_subrange 0 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) rt.toNat
      (skipState [2895,2896] s) = .error err finish) :
    AArch64_SysRegRead 3 0 0 crm op2 rt.toNat s = .error err finish := by
  let body := fun el => AArch64_AutoGen_SysRegRead el (integer_subrange 3 1 0)
    (integer_subrange 0 2 0) (integer_subrange 0 3 0) (integer_subrange op2 2 0)
    (integer_subrange crm 3 0) rt.toNat
  have wrap : ∃ tail, AArch64_SysRegRead 3 0 0 crm op2 rt.toNat = withTail rt body tail := by
    simp (config := { decide := true }) only [AArch64_SysRegRead, ↓reduceIte, pure_bind]
    exact ⟨_, rfl⟩
  obtain ⟨tail, actual⟩ := wrap
  rw [actual]
  exact withTail_error rt body tail s finish err stops

private theorem bv3_cases : ∀ x : BitVec 3,
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by decide
private theorem sub_op0 : integer_subrange (3 : Int) 1 0 = 3#2 := rfl
private theorem sub_op1 : integer_subrange (0 : Int) 2 0 = 0#3 := rfl
private theorem sub_crn : integer_subrange (0 : Int) 3 0 = 0#4 := rfl
private theorem sub_op2 (x : BitVec 3) : integer_subrange (x.toNat : Int) 2 0 = x := by
  rcases bv3_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem sub_crm (x : BitVec 3) : integer_subrange (x.toNat : Int) 3 0 = x.setWidth 4 := by
  rcases bv3_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem crm_lt (x : BitVec 3) : (x.setWidth 4).toNat < 8 := by
  rcases bv3_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem rq_of_evalTo {α : Type} {m : SailM α} {s : State} {v : α}
    (h : Translate.Proof.EvalTo m s v) :
    RQ s m v := by
  intro t e
  obtain ⟨u, hu, fr⟩ := h t e.1
  exact ⟨u, hu, fr.1, fr.2.1, fr.2.2.2.2.2.2, fr.2.2.1⟩

/-- **C1** (proved; statement `IdRegMrsTrap`, as frozen and amended by Doug 2026-12-09). -/
theorem idRegMrsTrap : IdRegMrsTrap := by
  intro s crm op2 rt e2 hel _hnrw hidst haa hE2 hHave hinstr
  have rqE2 : RQ s (EL2Enabled ()) e2 :=
    rq_of_evalTo (Translate.Proof.EvalTo.ofDetH (Translate.Proof.el2Enabled_det s) hE2 rfl)
  have hhave : Regime.haveEL s.regs (el0TrapTarget e2 (Register.HCR_EL2.get s.regs)) = true := by
    simp only [Translate.runVal, Regime.haveEL_run, Option.some.injEq] at hHave
    exact hHave
  let u := skipState [2895,2896] s
  have hsu : Same s u := ⟨skipState_regs _ _, rfl, rfl, rfl⟩
  obtain ⟨Y, s', ⟨record, hty, hsyn, rfl⟩, same', hrun⟩ :=
    C1.autoGen_lead s u op2 (crm.setWidth 4) (crm_lt crm) rt.toNat e2 hsu hel hidst haa rqE2 hhave
  have hsyn' : record.syndrome = idTrapIss crm op2 rt := by rw [hsyn, hinstr, C1.issOf_mrsIdWord]
  have hs' : s'.regs = s.regs ∧ s'.mem = s.mem :=
    ⟨same'.1.trans hsu.1, same'.2.1.trans hsu.2.1⟩
  refine ⟨record, s', hty, hsyn', hs'.1, hs'.2, ?_⟩
  cases hr : AArch64_TakeException (el0TrapTarget e2 (Register.HCR_EL2.get s.regs)) record
      s.regs._PC 0 s' with
  | ok v w => exact absurd hr (C1.takeException_noOk _ _ _ _ s' v w)
  | error err fin =>
    apply sysRegRead_error _ _ rt s fin err
    rw [hel, sub_op0, sub_op1, sub_crn, sub_op2, sub_crm]
    exact hrun.trans hr

end IsaWitness.Std.ArchFacts
