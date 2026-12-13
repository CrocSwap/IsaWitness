/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Defs
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.P.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
import IsaWitness.ModelIface.Core.P.Model.LocFrame.Copy

public import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

public noncomputable section

/-!
# Effect summaries (S1): proved laws

The S1 statements of the signed Phase-0 statement file
(`docs/armcert/l1-summary-phase0-statements.lean.txt`),
each with its statement text unchanged and a proof in place of its Phase-0 placeholder. Not yet
here:
the S1.4 bridge `prog_respects`. (`respects_memRead` is the S1.3 statement as amended by Doug on
2026-12-09.)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.SummaryPhase0
set_option autoImplicit false

open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.CS (ClosedCS)
section Bridge
open IsaWitness.Std.UserView.LocAlg

/-- Unfold the head constant of a `Respects m τ` goal's program (a model draw generator). -/
local elab "unfold_head" : tactic => Lean.Elab.Tactic.withMainContext do
  let t ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let some m := (if t.isAppOfArity ``Respects 3 then some (t.getArg! 1) else
      none) | Lean.throwError "not Respects"
  let some c := m.getAppFn.constName? | Lean.throwError "no head"
  Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent c)))

/-- Closure steps for draw generators, at reducible transparency (cheap to fail); `unfold_head`
exposes the
next generator, draw primitive or `internal_pick_at`. -/
local macro "draw_close" hf:term : tactic => `(tactic| repeat' first
  | with_reducible exact respects_pure _
  | with_reducible exact respects_chooseAt _ _
  | with_reducible exact respects_unreachable $hf
  | with_reducible refine respects_bind _ _ ?_ (fun _ => ?_)
  | (exfalso; contradiction)
  | split
  | exact respects_chooseAt _ _
  | exact respects_pure _
  | exact respects_unreachable $hf
  | unfold_head
  | refine respects_bind _ _ ?_ (fun _ => ?_))

/-! Draw lemmas for `ModelGen` constructors 1-142 of 854 (one per `ModelGen.run` arm). -/

set_option maxHeartbeats 4000000

theorem UndefLaws.«respects_mg_Access_variety» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_Access_variety l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_Access_strength» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_Access_strength l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_signal» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_signal l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_Configuration_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_Configuration_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DormantCtl_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DormantCtl_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_Feature» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_Feature l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ArchVersion» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ArchVersion l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SCRType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_SCRType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SCTLRType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_SCTLRType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MAIRType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MAIRType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_S1PIRType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_S1PIRType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_S1PORType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_S1PORType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_S2PIRType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_S2PIRType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ESRType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_ESRType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FPCRType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_FPCRType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBSRCType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_BRBSRCType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBTGTType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_BRBTGTType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBINFType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_BRBINFType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_Signal» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_Signal l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SecurityState» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SecurityState l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ProcState» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_ProcState l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PrivilegeLevel» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PrivilegeLevel l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_InstrSet» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_InstrSet l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DSBAlias» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_DSBAlias l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_WFxType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_WFxType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ExceptionalOccurrenceTargetState» {τ : Summary} (hf : τ.mayFail =
    true) (l : ChoiceLabel) :
    Respects (undefined_ExceptionalOccurrenceTargetState l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PARTIDspaceType» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PARTIDspaceType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AccessType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_AccessType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MemOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MemOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VARange» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_VARange l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MemAtomicOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_MemAtomicOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CacheOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_CacheOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CacheOpScope» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CacheOpScope l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CacheType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_CacheType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CachePASpace» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CachePASpace l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MemType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MemType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DeviceType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_DeviceType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MemAttrHints» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_MemAttrHints l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_Shareability» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_Shareability l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MemTagType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MemTagType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PASpace» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_PASpace l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GPCF» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_GPCF l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_Fault» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_Fault l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ErrorState» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_ErrorState l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_Permissions» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_Permissions l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_S1AccessControls» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_S1AccessControls l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_S2AccessControls» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_S2AccessControls l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MBReqDomain» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_MBReqDomain l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MBReqTypes» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MBReqTypes l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PrefetchHint» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PrefetchHint l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_Unpredictable» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_Unpredictable l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_Constraint» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_Constraint l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_RestrictType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_RestrictType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FPExc» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_FPExc l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FPRounding» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_FPRounding l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FPType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_FPType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BranchType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_BranchType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_InterruptID» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_InterruptID l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_Exception» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_Exception l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TranslationStage» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TranslationStage l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ATAccess» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_ATAccess l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_Regime» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_Regime l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TGx» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TGx l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DescriptorType» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DescriptorType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SDFType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_SDFType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SVECmp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_SVECmp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SMEExceptionType» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SMEExceptionType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GCSInstruction» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GCSInstruction l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MOPSStage» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MOPSStage l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FPCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_FPCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FPSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_FPSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_PMR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_PMR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TMState» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TMState l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TMFailure» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TMFailure l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PGSe» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_PGSe l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GPTTable» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_GPTTable l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GPTEntry» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_GPTEntry l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TimeStamp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TimeStamp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_OpType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_OpType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CountOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_CountOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ExtendType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_ExtendType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FPMaxMinOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_FPMaxMinOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FPUnaryOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_FPUnaryOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FPConvOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_FPConvOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MoveWideOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MoveWideOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ShiftType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_ShiftType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_LogicalOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_LogicalOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SystemHintOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_SystemHintOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PSTATEField» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PSTATEField l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TLBILevel» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TLBILevel l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TLBIOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TLBIOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TLBIMemAttr» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_TLBIMemAttr l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VBitOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_VBitOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CompareOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_CompareOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ImmediateOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ImmediateOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ReduceOp» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_ReduceOp l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CrossTriggerIn» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CrossTriggerIn l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_InterruptReq» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_InterruptReq l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg___InstrEnc» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined___InstrEnc l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SRType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_SRType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VCGEType» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_VCGEType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VFPNegMul» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_VFPNegMul l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VCGTtype» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_VCGTtype l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VBitOps» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_VBitOps l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_HCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SCR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_SCR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_SCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FPSCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_FPSCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ERRnFR_ElemType» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ERRnFR_ElemType l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CTR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HDCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_HDCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MDCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MDCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDSCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_EDSCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MDCCSR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MDCCSR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCNTENCLR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMCNTENCLR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCNTENCLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMCNTENCLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMCR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_PMCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMINTENCLR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMINTENCLR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMINTENCLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMINTENCLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMOVSCLR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMOVSCLR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMOVSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMOVSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MDCR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MDCR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCCFILTR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMCCFILTR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCCFILTR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMCCFILTR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCNTENSET_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMCNTENSET_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCNTENSET_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMCNTENSET_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMEVTYPER_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMEVTYPER_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMEVTYPER_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMEVTYPER_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMICFILTR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMICFILTR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SDCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_SDCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SDER32_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SDER32_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SDER32_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SDER32_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SDER_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_SDER_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMICNTR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMICNTR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMOVSSET_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMOVSSET_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_BRBCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_BRBCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBFCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_BRBFCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBTS_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_BRBTS_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHCTL_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHCTL_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDECR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_EDECR_Type l ()) τ := by
  draw_close hf

end Bridge

end IsaWitness.Std.SummaryPhase0
