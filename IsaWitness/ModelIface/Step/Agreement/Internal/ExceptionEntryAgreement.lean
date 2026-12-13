/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionDebugAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionBrbeAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionSErrorAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAccessAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.ExceptionEntryAgreementDefs
import IsaWitness.ModelIface.Step.ExceptionEntryAgreementDefs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionEntryAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure
    IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView (ResRel agree_mono')
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

@[expose] public section

private theorem agree_copy_whole {V : List Loc} {dst : Loc} {a b : Regs}
    (seed : Regs) (unique : ∀ l, overlap dst l = true → l = dst)
    (h : Agree V a b) : Agree V (dst.copy seed a) (dst.copy seed b) := by
  intro l hl
  cases he : overlap dst l with
  | true =>
    obtain rfl := unique l he
    rw [copy_src, copy_dst]
  | false =>
    have ha := Loc.copy_frame dst l he seed a l (by simp)
    have hb := Loc.copy_frame dst l he seed b l (by simp)
    exact agreeAt_trans (agreeAt_trans (agreeAt_symm ha) (h l hl)) hb

private theorem drawZeroUpper_agreement {V : List Loc} :
    ActionAgreement V SameNonRegs (ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER) := by
  intro s t ha hm
  have bump := sameNonRegs_bump 514 s t hm
  have oracle : s.choiceState = t.choiceState :=
    @congrArg State _ { s with regs := t.regs } t (fun u => u.choiceState) hm
  change ResRel V SameNonRegs
    (.ok (oracleChoiceSource.chooseAt .bool (nextLabel 514 s) s.choiceState) (bumpState 514 s))
    (.ok (oracleChoiceSource.chooseAt .bool (nextLabel 514 t) t.choiceState) (bumpState 514 t))
  rw [bump.2, oracle]
  exact ⟨rfl, ha, bump.1⟩

private theorem assert_agreement {V : List Loc} (p : Bool) (msg : String) :
    ActionAgreement V SameNonRegs (ArmFull.assert p msg) := by
  cases p
  · exact ActionAgreement.throw (.Assertion msg)
  · exact ActionAgreement.pure ()

private theorem fieldWhole (f : RField) (l : Loc) (h : overlap (.field f) l = true) :
    l = .field f := by
  cases l <;> simp_all [overlap, beq_iff_eq]

private theorem writeSingle {α : Type} {V : List Loc} (dst : Loc) (r : RegisterRef Regs α)
    (value : α) (unique : ∀ l, overlap dst l = true → l = dst)
    (copy : ∀ a b, dst.copy (r.set value a) b = r.set value b) :
    ActionAgreement V SameNonRegs (writeReg r value : SailM PUnit) := by
  intro s t ha hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  have agree := agree_copy_whole (r.set value s.regs) unique ha
  simpa only [copy] using agree

private theorem writePstate_agreement {V : List Loc} (p : ProcState) :
    ActionAgreement V SameNonRegs (writeReg Register.PSTATE p : SailM Unit) := by
  intro s t ha hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  intro l hl
  have c := congrArg (fun r : Regs => { r with PSTATE := p }) (ha l hl)
  cases l <;> try (first | exact c | rfl)
  case pstate f => cases f <;> rfl
  case field f => cases f <;> exact c

private theorem checkpointRead_agree {V : List Loc} (tx : Loc.field .TSTATE ∈ V)
    {a b : Regs} (ha : Agree V a b) : Register.TSTATE.get a = Register.TSTATE.get b :=
  @congrArg Regs TMState ((Loc.field .TSTATE).copy a b) b Regs.TSTATE (ha (.field .TSTATE) tx)

section
attribute [local irreducible] ActionAgreement

private theorem entryBType_agreement {V : List Loc} (v : BitVec 2) :
    ActionAgreement V SameNonRegs (writeReg Register.BTypeNext v : SailM Unit) :=
  writeSingle (.field .BTypeNext) Register.BTypeNext v (fieldWhole .BTypeNext) (fun _ _ => rfl)

private structure EntryActions (V : List Loc) : Prop where
  haveEl : ∀ el, ActionAgreement V SameNonRegs (HaveEL el)
  elUsing : ∀ el, ActionAgreement V SameNonRegs (ELUsingAArch32 el)
  usingArch32 : ActionAgreement V SameNonRegs (UsingAArch32 ())
  halted : ActionAgreement V SameNonRegs (Halted ())
  debugEntry : ∀ el e, ActionAgreement V SameNonRegs (AArch64_TakeExceptionInDebugState el e)
  sctlr : ∀ el, ActionAgreement V SameNonRegs (SCTLR_read el)
  sctlrCurrent : ActionAgreement V SameNonRegs (SCTLR_read__1 ())
  insertIesb : ∀ el, ActionAgreement V SameNonRegs (InsertIESBBeforeException el)
  serror : ∀ iesb, ActionAgreement V SameNonRegs (TakeUnmaskedPhysicalSErrorInterrupts iesb)
  transactionFailure : ∀ cause, ActionAgreement V SameNonRegs (FailTransaction cause false)
  gprUpper : ActionAgreement V SameNonRegs (AArch64_MaybeZeroRegisterUppers ())
  sveReset : ActionAgreement V SameNonRegs (ResetSVEState ())
  sveUpper : ∀ el, ActionAgreement V SameNonRegs (MaybeZeroSVEUppers el)
  el2 : ActionAgreement V SameNonRegs (EL2Enabled ())
  host : ActionAgreement V SameNonRegs (IsInHost ())
  elHost : ∀ el, ActionAgreement V SameNonRegs (ELIsInHost el)
  psr : ActionAgreement V SameNonRegs (GetPSRFromPSTATE .AArch64_NonDebugState 64)
  report : ∀ e el, ActionAgreement V SameNonRegs (AArch64_ReportException e el)
  vbar : ∀ el, ActionAgreement V SameNonRegs (VBAR_read el)
  vbarCurrent : ActionAgreement V SameNonRegs (VBAR_read__1 ())
  brbe : ∀ e ret target el syscall, ActionAgreement V SameNonRegs
      (BRBEException e ret target el syscall)
  exlock : ActionAgreement V SameNonRegs (GetCurrentEXLOCKEN ())
  spsr : ∀ w : BitVec 64, ActionAgreement V SameNonRegs (SPSR_set w)
  elr : ∀ w, ActionAgreement V SameNonRegs (ELR_set__1 w)
  branch : ∀ w : BitVec 64, ActionAgreement V SameNonRegs (BranchTo w .BranchType_EXCEPTION false)
  catchEntry : ActionAgreement V SameNonRegs (CheckExceptionCatch true)

set_option maxHeartbeats 1100000 in
private theorem takeExceptionSource_agreement {V : List Loc}
    (pstate : ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V)
    (feat : Loc.field .FeatureImpl ∈ V) (tx : Loc.field .TSTATE ∈ V)
    (scr : Loc.bBitVec_64 .SCR_EL3 ∈ V) (hcr : Loc.bBitVec_64 .HCR_EL2 ∈ V)
    (a : EntryActions V) (el : BitVec 2) (e : ExceptionRecord) (pc : BitVec 64) (offset : Int) :
    ActionAgreement V SameNonRegs (AArch64_TakeException el e pc offset) := by
  have c := agreeClosed V
  have feature (f : Feature) : ActionAgreement V SameNonRegs (IsFeatureImplemented f) :=
    feature_agreement feat f
  have query (w : Unpredictable) : ActionAgreement V SameNonRegs (ConstrainUnpredictableBool w) :=
    drawZeroUpper_agreement
  have endAction : ActionAgreement V SameNonRegs (EndOfInstruction ()) := ActionAgreement.throw _
  unfold AArch64_TakeException
  refine ActionAgreement.bind (α := Bool) ?_ (fun _ => ?_)
  · refine ActionAgreement.bind (a.haveEl _) (fun _ => ?_)
    clear feat tx scr hcr feature query endAction
    repeat'
      first
      | rl_heads c resolving (intro r r' hr; exact allPstate_agree hr pstate)
      | (ev_head ELUsingAArch32; exact a.elUsing _)
      | (ev_head ArmFull.readReg; apply c.readReg; intro r r' hr; exact allPstate_agree hr pstate)
  repeat'
    first
    | rl_heads c resolving (intro r r' hr; first
        | exact allPstate_agree hr pstate
        | exact checkpointRead_agree tx hr
        | exact agree_b64 hr .SCR_EL3 scr
        | exact agree_b64 hr .HCR_EL2 hcr)
    | (ev_head HaveEL; exact a.haveEl _)
    | (ev_head ELUsingAArch32; exact a.elUsing _)
    | (ev_head UsingAArch32; exact a.usingArch32)
    | (ev_head Halted; exact a.halted)
    | (ev_head AArch64_TakeExceptionInDebugState; exact a.debugEntry _ _)
    | (ev_head SCTLR_read; exact a.sctlr _)
    | (ev_head SCTLR_read__1; exact a.sctlrCurrent)
    | (ev_head InsertIESBBeforeException; exact a.insertIesb _)
    | (ev_head TakeUnmaskedPhysicalSErrorInterrupts; exact a.serror _)
    | (ev_head FailTransaction; exact a.transactionFailure _)
    | (ev_head AArch64_MaybeZeroRegisterUppers; exact a.gprUpper)
    | (ev_head ResetSVEState; exact a.sveReset)
    | (ev_head MaybeZeroSVEUppers; exact a.sveUpper _)
    | (ev_head EL2Enabled; exact a.el2)
    | (ev_head IsInHost; exact a.host)
    | (ev_head ELIsInHost; exact a.elHost _)
    | (ev_head GetPSRFromPSTATE; exact a.psr)
    | (ev_head AArch64_ReportException; exact a.report _ _)
    | (ev_head VBAR_read; exact a.vbar _)
    | (ev_head VBAR_read__1; exact a.vbarCurrent)
    | (ev_head BRBEException; exact a.brbe _ _ _ _ _)
    | (ev_head GetCurrentEXLOCKEN; exact a.exlock)
    | (ev_head SPSR_set; exact a.spsr _)
    | (ev_head ELR_set__1; exact a.elr _)
    | (ev_head BranchTo; exact a.branch _)
    | (ev_head CheckExceptionCatch; exact a.catchEntry)
    | (ev_head EndOfInstruction; exact endAction)
    | (ev_head IsFeatureImplemented; exact feature _)
    | (ev_head ConstrainUnpredictableBool; exact query _)
    | (ev_head ArmFull.readReg; apply c.readReg; intro r r' hr; first
        | exact allPstate_agree hr pstate
        | exact checkpointRead_agree tx hr
        | exact agree_b64 hr .SCR_EL3 scr
        | exact agree_b64 hr .HCR_EL2 hcr)
    | (ev_head ArmFull.writeReg;
        first | exact writePstate_agreement _ | exact entryBType_agreement _)
    | (ev_head PreSail.writeReg;
        first | exact writePstate_agreement _ | exact entryBType_agreement _)
    | (ev_head ArmFull.assert; exact assert_agreement _ _)
    | (ev_head undefined_bool_at; exact c.chooseAt .bool _)
    | ev_unfold_head
    | rl_prims c resolving (intro _ _ h; rfl)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

end

public theorem takeException_agreement {V : List Loc} (mem : ∀ l ∈ reads, l ∈ V)
    (el : BitVec 2) (er : ExceptionRecord) (pc : BitVec 64) (off : Int) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
      (AArch64_TakeException el er pc off) := by
  have dm : ∀ l ∈ ExceptionDebugAgreement.enableReads, l ∈ V :=
    fun l h => mem l (List.mem_append_left _ (List.mem_append_left _ h))
  have bm : ∀ l ∈ ExceptionBrbeAgreement.enableReads, l ∈ V :=
    fun l h => mem l (List.mem_append_left _ (List.mem_append_right _ h))
  have sm : ∀ l ∈ ExceptionSErrorAgreement.enableReads, l ∈ V :=
    fun l h => mem l (List.mem_append_right _ h)
  have rg := ExceptionDebugAgreement.coversRegime dm
  have pst := ExceptionDebugAgreement.coversPstate dm
  have tx := ExceptionDebugAgreement.coversTxn dm
  have vm := ExceptionDebugAgreement.coversVectors dm
  have branch : ∀ l ∈ branchReads, l ∈ V := fun l h => tx l (List.mem_append_right _ h)
  have checkpoint : ∀ l ∈ checkpointReads, l ∈ V := fun l h => tx l (List.mem_append_left _ h)
  have txState : Loc.field .TSTATE ∈ V :=
    checkpoint _ (List.mem_append_right _
                  (List.mem_append_left _ (List.mem_append_left _ (by decide))))
  have usingArch32 := ExceptionDebugAgreement.usingA32 dm
  refine takeExceptionSource_agreement pst (rg _ (by decide)) txState (rg _ (by decide))
      (rg _ (by decide))
      ?_ el er pc off
  exact {
    haveEl := haveEl_agreement rg
    elUsing := elUsingAny_agreement rg
    usingArch32 := usingArch32
    halted := ExceptionDebugAgreement.halted dm
    debugEntry := ExceptionDebugAgreement.debugEntry dm
    sctlr := ExceptionDebugAgreement.sctlr dm
    sctlrCurrent := ExceptionDebugAgreement.sctlrCurrent dm
    insertIesb := ExceptionLengthAgreement.ieSync
    serror := ExceptionSErrorAgreement.serror sm
    transactionFailure := ExceptionDebugAgreement.txnFailure dm
    gprUpper := ExceptionVectorAgreement.gprUpper vm usingArch32
    sveReset := ExceptionVectorAgreement.reset vm
    sveUpper := ExceptionVectorAgreement.sveUpper vm
    el2 := el2Enabled_agreement rg
    host := isInHost_agreement rg
    elHost := hostMode_agreement rg
    psr := ExceptionDebugAgreement.savedPsr dm
    report := ExceptionDebugAgreement.report dm
    vbar := ExceptionDebugAgreement.vbar dm
    vbarCurrent := ExceptionDebugAgreement.vbarCurrent dm
    brbe := ExceptionBrbeAgreement.brbeEntry bm
    exlock := ExceptionDebugAgreement.exlock dm
    spsr := ExceptionDebugAgreement.spsr dm
    elr := ExceptionDebugAgreement.elr dm
    branch := exceptionBranch_agreement branch
    catchEntry := ExceptionDebugAgreement.catchEntry dm
  }


end
end IsaWitness.Std.UserView.ExceptionEntryAgreement
