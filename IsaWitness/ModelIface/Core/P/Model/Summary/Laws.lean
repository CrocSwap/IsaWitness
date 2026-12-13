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
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Undef1
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Undef2
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Undef3
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Undef4
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Undef5
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Undef6

@[expose] public noncomputable section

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

set_option maxHeartbeats 4000000 in
/-- Every draw respects any summary that allows model errors (an empty `range` or pick list is
  `Unreachable`). -/
theorem respects_undef {α : Type} {τ : Summary} (hf : τ.mayFail = true) (u : Undef α) (l :
    ChoiceLabel) :
    Respects (u.run l) τ := by
  cases u with
  | range lo hi =>
    simp only [Undef.run, undefined_range_at, PreSail.undefined_range_at]
    draw_close hf
  | model g =>
    cases g with
    | «Access_variety» => exact UndefLaws.«respects_mg_Access_variety» hf l
    | «Access_strength» => exact UndefLaws.«respects_mg_Access_strength» hf l
    | «signal» => exact UndefLaws.«respects_mg_signal» hf l
    | «Configuration_Type» => exact UndefLaws.«respects_mg_Configuration_Type» hf l
    | «DormantCtl_Type» => exact UndefLaws.«respects_mg_DormantCtl_Type» hf l
    | «Feature» => exact UndefLaws.«respects_mg_Feature» hf l
    | «ArchVersion» => exact UndefLaws.«respects_mg_ArchVersion» hf l
    | «SCRType» => exact UndefLaws.«respects_mg_SCRType» hf l
    | «SCTLRType» => exact UndefLaws.«respects_mg_SCTLRType» hf l
    | «MAIRType» => exact UndefLaws.«respects_mg_MAIRType» hf l
    | «S1PIRType» => exact UndefLaws.«respects_mg_S1PIRType» hf l
    | «S1PORType» => exact UndefLaws.«respects_mg_S1PORType» hf l
    | «S2PIRType» => exact UndefLaws.«respects_mg_S2PIRType» hf l
    | «ESRType» => exact UndefLaws.«respects_mg_ESRType» hf l
    | «FPCRType» => exact UndefLaws.«respects_mg_FPCRType» hf l
    | «BRBSRCType» => exact UndefLaws.«respects_mg_BRBSRCType» hf l
    | «BRBTGTType» => exact UndefLaws.«respects_mg_BRBTGTType» hf l
    | «BRBINFType» => exact UndefLaws.«respects_mg_BRBINFType» hf l
    | «Signal» => exact UndefLaws.«respects_mg_Signal» hf l
    | «SecurityState» => exact UndefLaws.«respects_mg_SecurityState» hf l
    | «ProcState» => exact UndefLaws.«respects_mg_ProcState» hf l
    | «PrivilegeLevel» => exact UndefLaws.«respects_mg_PrivilegeLevel» hf l
    | «InstrSet» => exact UndefLaws.«respects_mg_InstrSet» hf l
    | «DSBAlias» => exact UndefLaws.«respects_mg_DSBAlias» hf l
    | «WFxType» => exact UndefLaws.«respects_mg_WFxType» hf l
    | «ExceptionalOccurrenceTargetState» =>
        exact UndefLaws.«respects_mg_ExceptionalOccurrenceTargetState» hf l
    | «PARTIDspaceType» => exact UndefLaws.«respects_mg_PARTIDspaceType» hf l
    | «AccessType» => exact UndefLaws.«respects_mg_AccessType» hf l
    | «MemOp» => exact UndefLaws.«respects_mg_MemOp» hf l
    | «VARange» => exact UndefLaws.«respects_mg_VARange» hf l
    | «MemAtomicOp» => exact UndefLaws.«respects_mg_MemAtomicOp» hf l
    | «CacheOp» => exact UndefLaws.«respects_mg_CacheOp» hf l
    | «CacheOpScope» => exact UndefLaws.«respects_mg_CacheOpScope» hf l
    | «CacheType» => exact UndefLaws.«respects_mg_CacheType» hf l
    | «CachePASpace» => exact UndefLaws.«respects_mg_CachePASpace» hf l
    | «MemType» => exact UndefLaws.«respects_mg_MemType» hf l
    | «DeviceType» => exact UndefLaws.«respects_mg_DeviceType» hf l
    | «MemAttrHints» => exact UndefLaws.«respects_mg_MemAttrHints» hf l
    | «Shareability» => exact UndefLaws.«respects_mg_Shareability» hf l
    | «MemTagType» => exact UndefLaws.«respects_mg_MemTagType» hf l
    | «PASpace» => exact UndefLaws.«respects_mg_PASpace» hf l
    | «GPCF» => exact UndefLaws.«respects_mg_GPCF» hf l
    | «Fault» => exact UndefLaws.«respects_mg_Fault» hf l
    | «ErrorState» => exact UndefLaws.«respects_mg_ErrorState» hf l
    | «Permissions» => exact UndefLaws.«respects_mg_Permissions» hf l
    | «S1AccessControls» => exact UndefLaws.«respects_mg_S1AccessControls» hf l
    | «S2AccessControls» => exact UndefLaws.«respects_mg_S2AccessControls» hf l
    | «MBReqDomain» => exact UndefLaws.«respects_mg_MBReqDomain» hf l
    | «MBReqTypes» => exact UndefLaws.«respects_mg_MBReqTypes» hf l
    | «PrefetchHint» => exact UndefLaws.«respects_mg_PrefetchHint» hf l
    | «Unpredictable» => exact UndefLaws.«respects_mg_Unpredictable» hf l
    | «Constraint» => exact UndefLaws.«respects_mg_Constraint» hf l
    | «RestrictType» => exact UndefLaws.«respects_mg_RestrictType» hf l
    | «FPExc» => exact UndefLaws.«respects_mg_FPExc» hf l
    | «FPRounding» => exact UndefLaws.«respects_mg_FPRounding» hf l
    | «FPType» => exact UndefLaws.«respects_mg_FPType» hf l
    | «BranchType» => exact UndefLaws.«respects_mg_BranchType» hf l
    | «InterruptID» => exact UndefLaws.«respects_mg_InterruptID» hf l
    | «Exception» => exact UndefLaws.«respects_mg_Exception» hf l
    | «TranslationStage» => exact UndefLaws.«respects_mg_TranslationStage» hf l
    | «ATAccess» => exact UndefLaws.«respects_mg_ATAccess» hf l
    | «Regime» => exact UndefLaws.«respects_mg_Regime» hf l
    | «TGx» => exact UndefLaws.«respects_mg_TGx» hf l
    | «DescriptorType» => exact UndefLaws.«respects_mg_DescriptorType» hf l
    | «SDFType» => exact UndefLaws.«respects_mg_SDFType» hf l
    | «SVECmp» => exact UndefLaws.«respects_mg_SVECmp» hf l
    | «SMEExceptionType» => exact UndefLaws.«respects_mg_SMEExceptionType» hf l
    | «GCSInstruction» => exact UndefLaws.«respects_mg_GCSInstruction» hf l
    | «MOPSStage» => exact UndefLaws.«respects_mg_MOPSStage» hf l
    | «FPCR_Type» => exact UndefLaws.«respects_mg_FPCR_Type» hf l
    | «FPSR_Type» => exact UndefLaws.«respects_mg_FPSR_Type» hf l
    | «ICC_PMR_EL1_Type» => exact UndefLaws.«respects_mg_ICC_PMR_EL1_Type» hf l
    | «TMState» => exact UndefLaws.«respects_mg_TMState» hf l
    | «TMFailure» => exact UndefLaws.«respects_mg_TMFailure» hf l
    | «PGSe» => exact UndefLaws.«respects_mg_PGSe» hf l
    | «GPTTable» => exact UndefLaws.«respects_mg_GPTTable» hf l
    | «GPTEntry» => exact UndefLaws.«respects_mg_GPTEntry» hf l
    | «TimeStamp» => exact UndefLaws.«respects_mg_TimeStamp» hf l
    | «OpType» => exact UndefLaws.«respects_mg_OpType» hf l
    | «CountOp» => exact UndefLaws.«respects_mg_CountOp» hf l
    | «ExtendType» => exact UndefLaws.«respects_mg_ExtendType» hf l
    | «FPMaxMinOp» => exact UndefLaws.«respects_mg_FPMaxMinOp» hf l
    | «FPUnaryOp» => exact UndefLaws.«respects_mg_FPUnaryOp» hf l
    | «FPConvOp» => exact UndefLaws.«respects_mg_FPConvOp» hf l
    | «MoveWideOp» => exact UndefLaws.«respects_mg_MoveWideOp» hf l
    | «ShiftType» => exact UndefLaws.«respects_mg_ShiftType» hf l
    | «LogicalOp» => exact UndefLaws.«respects_mg_LogicalOp» hf l
    | «SystemHintOp» => exact UndefLaws.«respects_mg_SystemHintOp» hf l
    | «PSTATEField» => exact UndefLaws.«respects_mg_PSTATEField» hf l
    | «TLBILevel» => exact UndefLaws.«respects_mg_TLBILevel» hf l
    | «TLBIOp» => exact UndefLaws.«respects_mg_TLBIOp» hf l
    | «TLBIMemAttr» => exact UndefLaws.«respects_mg_TLBIMemAttr» hf l
    | «VBitOp» => exact UndefLaws.«respects_mg_VBitOp» hf l
    | «CompareOp» => exact UndefLaws.«respects_mg_CompareOp» hf l
    | «ImmediateOp» => exact UndefLaws.«respects_mg_ImmediateOp» hf l
    | «ReduceOp» => exact UndefLaws.«respects_mg_ReduceOp» hf l
    | «CrossTriggerIn» => exact UndefLaws.«respects_mg_CrossTriggerIn» hf l
    | «InterruptReq» => exact UndefLaws.«respects_mg_InterruptReq» hf l
    | «__InstrEnc» => exact UndefLaws.«respects_mg___InstrEnc» hf l
    | «SRType» => exact UndefLaws.«respects_mg_SRType» hf l
    | «VCGEType» => exact UndefLaws.«respects_mg_VCGEType» hf l
    | «VFPNegMul» => exact UndefLaws.«respects_mg_VFPNegMul» hf l
    | «VCGTtype» => exact UndefLaws.«respects_mg_VCGTtype» hf l
    | «VBitOps» => exact UndefLaws.«respects_mg_VBitOps» hf l
    | «HCR_EL2_Type» => exact UndefLaws.«respects_mg_HCR_EL2_Type» hf l
    | «SCR_EL3_Type» => exact UndefLaws.«respects_mg_SCR_EL3_Type» hf l
    | «SCR_Type» => exact UndefLaws.«respects_mg_SCR_Type» hf l
    | «FPSCR_Type» => exact UndefLaws.«respects_mg_FPSCR_Type» hf l
    | «ERRnFR_ElemType» => exact UndefLaws.«respects_mg_ERRnFR_ElemType» hf l
    | «CTR_EL0_Type» => exact UndefLaws.«respects_mg_CTR_EL0_Type» hf l
    | «HDCR_Type» => exact UndefLaws.«respects_mg_HDCR_Type» hf l
    | «MDCR_EL2_Type» => exact UndefLaws.«respects_mg_MDCR_EL2_Type» hf l
    | «EDSCR_Type» => exact UndefLaws.«respects_mg_EDSCR_Type» hf l
    | «MDCCSR_EL0_Type» => exact UndefLaws.«respects_mg_MDCCSR_EL0_Type» hf l
    | «PMCNTENCLR_EL0_Type» => exact UndefLaws.«respects_mg_PMCNTENCLR_EL0_Type» hf l
    | «PMCNTENCLR_Type» => exact UndefLaws.«respects_mg_PMCNTENCLR_Type» hf l
    | «PMCR_EL0_Type» => exact UndefLaws.«respects_mg_PMCR_EL0_Type» hf l
    | «PMCR_Type» => exact UndefLaws.«respects_mg_PMCR_Type» hf l
    | «PMINTENCLR_EL1_Type» => exact UndefLaws.«respects_mg_PMINTENCLR_EL1_Type» hf l
    | «PMINTENCLR_Type» => exact UndefLaws.«respects_mg_PMINTENCLR_Type» hf l
    | «PMOVSCLR_EL0_Type» => exact UndefLaws.«respects_mg_PMOVSCLR_EL0_Type» hf l
    | «PMOVSR_Type» => exact UndefLaws.«respects_mg_PMOVSR_Type» hf l
    | «MDCR_EL3_Type» => exact UndefLaws.«respects_mg_MDCR_EL3_Type» hf l
    | «PMCCFILTR_EL0_Type» => exact UndefLaws.«respects_mg_PMCCFILTR_EL0_Type» hf l
    | «PMCCFILTR_Type» => exact UndefLaws.«respects_mg_PMCCFILTR_Type» hf l
    | «PMCNTENSET_EL0_Type» => exact UndefLaws.«respects_mg_PMCNTENSET_EL0_Type» hf l
    | «PMCNTENSET_Type» => exact UndefLaws.«respects_mg_PMCNTENSET_Type» hf l
    | «PMEVTYPER_EL0_Type» => exact UndefLaws.«respects_mg_PMEVTYPER_EL0_Type» hf l
    | «PMEVTYPER_Type» => exact UndefLaws.«respects_mg_PMEVTYPER_Type» hf l
    | «PMICFILTR_EL0_Type» => exact UndefLaws.«respects_mg_PMICFILTR_EL0_Type» hf l
    | «SDCR_Type» => exact UndefLaws.«respects_mg_SDCR_Type» hf l
    | «SDER32_EL2_Type» => exact UndefLaws.«respects_mg_SDER32_EL2_Type» hf l
    | «SDER32_EL3_Type» => exact UndefLaws.«respects_mg_SDER32_EL3_Type» hf l
    | «SDER_Type» => exact UndefLaws.«respects_mg_SDER_Type» hf l
    | «PMICNTR_EL0_Type» => exact UndefLaws.«respects_mg_PMICNTR_EL0_Type» hf l
    | «PMOVSSET_EL0_Type» => exact UndefLaws.«respects_mg_PMOVSSET_EL0_Type» hf l
    | «BRBCR_EL1_Type» => exact UndefLaws.«respects_mg_BRBCR_EL1_Type» hf l
    | «BRBCR_EL2_Type» => exact UndefLaws.«respects_mg_BRBCR_EL2_Type» hf l
    | «BRBFCR_EL1_Type» => exact UndefLaws.«respects_mg_BRBFCR_EL1_Type» hf l
    | «BRBTS_EL1_Type» => exact UndefLaws.«respects_mg_BRBTS_EL1_Type» hf l
    | «CNTHCTL_EL2_Type» => exact UndefLaws.«respects_mg_CNTHCTL_EL2_Type» hf l
    | «EDECR_Type» => exact UndefLaws.«respects_mg_EDECR_Type» hf l
    | «DSPSR_EL0_Type» => exact UndefLaws.«respects_mg_DSPSR_EL0_Type» hf l
    | «DSPSR_Type» => exact UndefLaws.«respects_mg_DSPSR_Type» hf l
    | «DSPSR2_Type» => exact UndefLaws.«respects_mg_DSPSR2_Type» hf l
    | «TCR_EL1_Type» => exact UndefLaws.«respects_mg_TCR_EL1_Type» hf l
    | «TCR_EL2_Type» => exact UndefLaws.«respects_mg_TCR_EL2_Type» hf l
    | «TCR_EL3_Type» => exact UndefLaws.«respects_mg_TCR_EL3_Type» hf l
    | «BRBIDR0_EL1_Type» => exact UndefLaws.«respects_mg_BRBIDR0_EL1_Type» hf l
    | «PMSIDR_EL1_Type» => exact UndefLaws.«respects_mg_PMSIDR_EL1_Type» hf l
    | «PMSCR_EL1_Type» => exact UndefLaws.«respects_mg_PMSCR_EL1_Type» hf l
    | «PMSCR_EL2_Type» => exact UndefLaws.«respects_mg_PMSCR_EL2_Type» hf l
    | «PMBLIMITR_EL1_Type» => exact UndefLaws.«respects_mg_PMBLIMITR_EL1_Type» hf l
    | «PMBSR_EL1_Type» => exact UndefLaws.«respects_mg_PMBSR_EL1_Type» hf l
    | «ZCR_EL1_Type» => exact UndefLaws.«respects_mg_ZCR_EL1_Type» hf l
    | «ZCR_EL2_Type» => exact UndefLaws.«respects_mg_ZCR_EL2_Type» hf l
    | «ZCR_EL3_Type» => exact UndefLaws.«respects_mg_ZCR_EL3_Type» hf l
    | «SMCR_EL1_Type» => exact UndefLaws.«respects_mg_SMCR_EL1_Type» hf l
    | «SMCR_EL2_Type» => exact UndefLaws.«respects_mg_SMCR_EL2_Type» hf l
    | «SMCR_EL3_Type» => exact UndefLaws.«respects_mg_SMCR_EL3_Type» hf l
    | «GCSPR_EL0_Type» => exact UndefLaws.«respects_mg_GCSPR_EL0_Type» hf l
    | «GCSPR_EL1_Type» => exact UndefLaws.«respects_mg_GCSPR_EL1_Type» hf l
    | «GCSPR_EL2_Type» => exact UndefLaws.«respects_mg_GCSPR_EL2_Type» hf l
    | «GCSPR_EL3_Type» => exact UndefLaws.«respects_mg_GCSPR_EL3_Type» hf l
    | «CPACR_EL1_Type» => exact UndefLaws.«respects_mg_CPACR_EL1_Type» hf l
    | «CPTR_EL2_Type» => exact UndefLaws.«respects_mg_CPTR_EL2_Type» hf l
    | «CPTR_EL3_Type» => exact UndefLaws.«respects_mg_CPTR_EL3_Type» hf l
    | «CPACR_Type» => exact UndefLaws.«respects_mg_CPACR_Type» hf l
    | «HCPTR_Type» => exact UndefLaws.«respects_mg_HCPTR_Type» hf l
    | «NSACR_Type» => exact UndefLaws.«respects_mg_NSACR_Type» hf l
    | «DBGOSDLR_Type» => exact UndefLaws.«respects_mg_DBGOSDLR_Type» hf l
    | «OSDLR_EL1_Type» => exact UndefLaws.«respects_mg_OSDLR_EL1_Type» hf l
    | «DBGPRCR_EL1_Type» => exact UndefLaws.«respects_mg_DBGPRCR_EL1_Type» hf l
    | «DBGPRCR_Type» => exact UndefLaws.«respects_mg_DBGPRCR_Type» hf l
    | «GCSCR_EL1_Type» => exact UndefLaws.«respects_mg_GCSCR_EL1_Type» hf l
    | «GCSCR_EL2_Type» => exact UndefLaws.«respects_mg_GCSCR_EL2_Type» hf l
    | «GCSCR_EL3_Type» => exact UndefLaws.«respects_mg_GCSCR_EL3_Type» hf l
    | «MDSCR_EL1_Type» => exact UndefLaws.«respects_mg_MDSCR_EL1_Type» hf l
    | «OSLSR_EL1_Type» => exact UndefLaws.«respects_mg_OSLSR_EL1_Type» hf l
    | «DBGOSLSR_Type» => exact UndefLaws.«respects_mg_DBGOSLSR_Type» hf l
    | «HCR_Type» => exact UndefLaws.«respects_mg_HCR_Type» hf l
    | «HSCTLR_Type» => exact UndefLaws.«respects_mg_HSCTLR_Type» hf l
    | «SCTLR_EL2_Type» => exact UndefLaws.«respects_mg_SCTLR_EL2_Type» hf l
    | «SCTLR_EL1_Type» => exact UndefLaws.«respects_mg_SCTLR_EL1_Type» hf l
    | «SCTLR_EL3_Type» => exact UndefLaws.«respects_mg_SCTLR_EL3_Type» hf l
    | «SCTLR_Type» => exact UndefLaws.«respects_mg_SCTLR_Type» hf l
    | «ESR_EL1_Type» => exact UndefLaws.«respects_mg_ESR_EL1_Type» hf l
    | «ESR_EL2_Type» => exact UndefLaws.«respects_mg_ESR_EL2_Type» hf l
    | «ESR_EL3_Type» => exact UndefLaws.«respects_mg_ESR_EL3_Type» hf l
    | «HPFAR_EL2_Type» => exact UndefLaws.«respects_mg_HPFAR_EL2_Type» hf l
    | «MFAR_EL3_Type» => exact UndefLaws.«respects_mg_MFAR_EL3_Type» hf l
    | «PFAR_EL1_Type» => exact UndefLaws.«respects_mg_PFAR_EL1_Type» hf l
    | «PFAR_EL2_Type» => exact UndefLaws.«respects_mg_PFAR_EL2_Type» hf l
    | «SPSR_EL1_Type» => exact UndefLaws.«respects_mg_SPSR_EL1_Type» hf l
    | «SPSR_EL2_Type» => exact UndefLaws.«respects_mg_SPSR_EL2_Type» hf l
    | «SPSR_EL3_Type» => exact UndefLaws.«respects_mg_SPSR_EL3_Type» hf l
    | «SPSR_abt_Type» => exact UndefLaws.«respects_mg_SPSR_abt_Type» hf l
    | «SPSR_fiq_Type» => exact UndefLaws.«respects_mg_SPSR_fiq_Type» hf l
    | «SPSR_hyp_Type» => exact UndefLaws.«respects_mg_SPSR_hyp_Type» hf l
    | «SPSR_irq_Type» => exact UndefLaws.«respects_mg_SPSR_irq_Type» hf l
    | «SPSR_mon_Type» => exact UndefLaws.«respects_mg_SPSR_mon_Type» hf l
    | «SPSR_svc_Type» => exact UndefLaws.«respects_mg_SPSR_svc_Type» hf l
    | «SPSR_und_Type» => exact UndefLaws.«respects_mg_SPSR_und_Type» hf l
    | «EDECCR_Type» => exact UndefLaws.«respects_mg_EDECCR_Type» hf l
    | «OSECCR_EL1_Type» => exact UndefLaws.«respects_mg_OSECCR_EL1_Type» hf l
    | «EDESR_Type» => exact UndefLaws.«respects_mg_EDESR_Type» hf l
    | «GCSCRE0_EL1_Type» => exact UndefLaws.«respects_mg_GCSCRE0_EL1_Type» hf l
    | «HCRX_EL2_Type» => exact UndefLaws.«respects_mg_HCRX_EL2_Type» hf l
    | «MPAM2_EL2_Type» => exact UndefLaws.«respects_mg_MPAM2_EL2_Type» hf l
    | «MPAM3_EL3_Type» => exact UndefLaws.«respects_mg_MPAM3_EL3_Type» hf l
    | «MPAM1_EL1_Type» => exact UndefLaws.«respects_mg_MPAM1_EL1_Type» hf l
    | «MPAMIDR_EL1_Type» => exact UndefLaws.«respects_mg_MPAMIDR_EL1_Type» hf l
    | «MPAMHCR_EL2_Type» => exact UndefLaws.«respects_mg_MPAMHCR_EL2_Type» hf l
    | «MPAMVPM0_EL2_Type» => exact UndefLaws.«respects_mg_MPAMVPM0_EL2_Type» hf l
    | «MPAMVPMV_EL2_Type» => exact UndefLaws.«respects_mg_MPAMVPMV_EL2_Type» hf l
    | «MPAMVPM1_EL2_Type» => exact UndefLaws.«respects_mg_MPAMVPM1_EL2_Type» hf l
    | «MPAMVPM2_EL2_Type» => exact UndefLaws.«respects_mg_MPAMVPM2_EL2_Type» hf l
    | «MPAMVPM3_EL2_Type» => exact UndefLaws.«respects_mg_MPAMVPM3_EL2_Type» hf l
    | «MPAMVPM4_EL2_Type» => exact UndefLaws.«respects_mg_MPAMVPM4_EL2_Type» hf l
    | «MPAMVPM5_EL2_Type» => exact UndefLaws.«respects_mg_MPAMVPM5_EL2_Type» hf l
    | «MPAMVPM6_EL2_Type» => exact UndefLaws.«respects_mg_MPAMVPM6_EL2_Type» hf l
    | «MPAMVPM7_EL2_Type» => exact UndefLaws.«respects_mg_MPAMVPM7_EL2_Type» hf l
    | «MPAM0_EL1_Type» => exact UndefLaws.«respects_mg_MPAM0_EL1_Type» hf l
    | «MPAMSM_EL1_Type» => exact UndefLaws.«respects_mg_MPAMSM_EL1_Type» hf l
    | «CLIDR_EL1_Type» => exact UndefLaws.«respects_mg_CLIDR_EL1_Type» hf l
    | «CONTEXTIDR_EL1_Type» => exact UndefLaws.«respects_mg_CONTEXTIDR_EL1_Type» hf l
    | «TTBCR_Type» => exact UndefLaws.«respects_mg_TTBCR_Type» hf l
    | «CONTEXTIDR_Type» => exact UndefLaws.«respects_mg_CONTEXTIDR_Type» hf l
    | «TTBR0_Type» => exact UndefLaws.«respects_mg_TTBR0_Type» hf l
    | «TTBR0_EL1_Type» => exact UndefLaws.«respects_mg_TTBR0_EL1_Type» hf l
    | «HTTBR_Type» => exact UndefLaws.«respects_mg_HTTBR_Type» hf l
    | «TTBR0_EL2_Type» => exact UndefLaws.«respects_mg_TTBR0_EL2_Type» hf l
    | «TTBR1_Type» => exact UndefLaws.«respects_mg_TTBR1_Type» hf l
    | «TTBR1_EL1_Type» => exact UndefLaws.«respects_mg_TTBR1_EL1_Type» hf l
    | «TTBR1_EL2_Type» => exact UndefLaws.«respects_mg_TTBR1_EL2_Type» hf l
    | «HPFAR_Type» => exact UndefLaws.«respects_mg_HPFAR_Type» hf l
    | «HSR_Type» => exact UndefLaws.«respects_mg_HSR_Type» hf l
    | «MVBAR_Type» => exact UndefLaws.«respects_mg_MVBAR_Type» hf l
    | «DFSR_Type» => exact UndefLaws.«respects_mg_DFSR_Type» hf l
    | «IFSR32_EL2_Type» => exact UndefLaws.«respects_mg_IFSR32_EL2_Type» hf l
    | «IFSR_Type» => exact UndefLaws.«respects_mg_IFSR_Type» hf l
    | «DBGDSCRext_Type» => exact UndefLaws.«respects_mg_DBGDSCRext_Type» hf l
    | «DBGDSCRint_Type» => exact UndefLaws.«respects_mg_DBGDSCRint_Type» hf l
    | «HCR2_Type» => exact UndefLaws.«respects_mg_HCR2_Type» hf l
    | «SCTLR2_EL1_Type» => exact UndefLaws.«respects_mg_SCTLR2_EL1_Type» hf l
    | «SCTLR2_EL2_Type» => exact UndefLaws.«respects_mg_SCTLR2_EL2_Type» hf l
    | «FPEXC32_EL2_Type» => exact UndefLaws.«respects_mg_FPEXC32_EL2_Type» hf l
    | «FPEXC_Type» => exact UndefLaws.«respects_mg_FPEXC_Type» hf l
    | «CNTHP_CTL_EL2_Type» => exact UndefLaws.«respects_mg_CNTHP_CTL_EL2_Type» hf l
    | «CNTHP_CTL_Type» => exact UndefLaws.«respects_mg_CNTHP_CTL_Type» hf l
    | «CNTHP_CVAL_EL2_Type» => exact UndefLaws.«respects_mg_CNTHP_CVAL_EL2_Type» hf l
    | «CNTHP_CVAL_Type» => exact UndefLaws.«respects_mg_CNTHP_CVAL_Type» hf l
    | «CNTP_CTL_EL0_Type» => exact UndefLaws.«respects_mg_CNTP_CTL_EL0_Type» hf l
    | «CNTP_CTL_Type» => exact UndefLaws.«respects_mg_CNTP_CTL_Type» hf l
    | «CNTP_CVAL_EL0_Type» => exact UndefLaws.«respects_mg_CNTP_CVAL_EL0_Type» hf l
    | «CNTP_CVAL_Type» => exact UndefLaws.«respects_mg_CNTP_CVAL_Type» hf l
    | «CNTV_CTL_EL0_Type» => exact UndefLaws.«respects_mg_CNTV_CTL_EL0_Type» hf l
    | «CNTV_CVAL_EL0_Type» => exact UndefLaws.«respects_mg_CNTV_CVAL_EL0_Type» hf l
    | «CNTHPS_CTL_EL2_Type» => exact UndefLaws.«respects_mg_CNTHPS_CTL_EL2_Type» hf l
    | «CNTHPS_CVAL_EL2_Type» => exact UndefLaws.«respects_mg_CNTHPS_CVAL_EL2_Type» hf l
    | «CNTHVS_CTL_EL2_Type» => exact UndefLaws.«respects_mg_CNTHVS_CTL_EL2_Type» hf l
    | «CNTHVS_CVAL_EL2_Type» => exact UndefLaws.«respects_mg_CNTHVS_CVAL_EL2_Type» hf l
    | «CNTHV_CTL_EL2_Type» => exact UndefLaws.«respects_mg_CNTHV_CTL_EL2_Type» hf l
    | «CNTHV_CVAL_EL2_Type» => exact UndefLaws.«respects_mg_CNTHV_CVAL_EL2_Type» hf l
    | «CNTPS_CTL_EL1_Type» => exact UndefLaws.«respects_mg_CNTPS_CTL_EL1_Type» hf l
    | «CNTPS_CVAL_EL1_Type» => exact UndefLaws.«respects_mg_CNTPS_CVAL_EL1_Type» hf l
    | «CNTCR_Type» => exact UndefLaws.«respects_mg_CNTCR_Type» hf l
    | «CNTSCR_Type» => exact UndefLaws.«respects_mg_CNTSCR_Type» hf l
    | «CNTKCTL_EL1_Type» => exact UndefLaws.«respects_mg_CNTKCTL_EL1_Type» hf l
    | «GPCCR_EL3_Type» => exact UndefLaws.«respects_mg_GPCCR_EL3_Type» hf l
    | «GPTBR_EL3_Type» => exact UndefLaws.«respects_mg_GPTBR_EL3_Type» hf l
    | «GICC_CTLR_Type» => exact UndefLaws.«respects_mg_GICC_CTLR_Type» hf l
    | «MAIR2_EL1_Type» => exact UndefLaws.«respects_mg_MAIR2_EL1_Type» hf l
    | «MAIR_EL1_Type» => exact UndefLaws.«respects_mg_MAIR_EL1_Type» hf l
    | «PIRE0_EL1_Type» => exact UndefLaws.«respects_mg_PIRE0_EL1_Type» hf l
    | «PIR_EL1_Type» => exact UndefLaws.«respects_mg_PIR_EL1_Type» hf l
    | «TCR2_EL1_Type» => exact UndefLaws.«respects_mg_TCR2_EL1_Type» hf l
    | «MAIR2_EL2_Type» => exact UndefLaws.«respects_mg_MAIR2_EL2_Type» hf l
    | «MAIR_EL2_Type» => exact UndefLaws.«respects_mg_MAIR_EL2_Type» hf l
    | «PIR_EL2_Type» => exact UndefLaws.«respects_mg_PIR_EL2_Type» hf l
    | «TCR2_EL2_Type» => exact UndefLaws.«respects_mg_TCR2_EL2_Type» hf l
    | «PIRE0_EL2_Type» => exact UndefLaws.«respects_mg_PIRE0_EL2_Type» hf l
    | «MAIR2_EL3_Type» => exact UndefLaws.«respects_mg_MAIR2_EL3_Type» hf l
    | «MAIR_EL3_Type» => exact UndefLaws.«respects_mg_MAIR_EL3_Type» hf l
    | «PIR_EL3_Type» => exact UndefLaws.«respects_mg_PIR_EL3_Type» hf l
    | «SCTLR2_EL3_Type» => exact UndefLaws.«respects_mg_SCTLR2_EL3_Type» hf l
    | «TTBR0_EL3_Type» => exact UndefLaws.«respects_mg_TTBR0_EL3_Type» hf l
    | «CNTKCTL_Type» => exact UndefLaws.«respects_mg_CNTKCTL_Type» hf l
    | «GCR_EL1_Type» => exact UndefLaws.«respects_mg_GCR_EL1_Type» hf l
    | «RGSR_EL1_Type» => exact UndefLaws.«respects_mg_RGSR_EL1_Type» hf l
    | «TFSRE0_EL1_Type» => exact UndefLaws.«respects_mg_TFSRE0_EL1_Type» hf l
    | «TFSR_EL1_Type» => exact UndefLaws.«respects_mg_TFSR_EL1_Type» hf l
    | «TFSR_EL2_Type» => exact UndefLaws.«respects_mg_TFSR_EL2_Type» hf l
    | «TFSR_EL3_Type» => exact UndefLaws.«respects_mg_TFSR_EL3_Type» hf l
    | «CONTEXTIDR_EL2_Type» => exact UndefLaws.«respects_mg_CONTEXTIDR_EL2_Type» hf l
    | «DBGBCR_EL1_Type» => exact UndefLaws.«respects_mg_DBGBCR_EL1_Type» hf l
    | «DBGBVR_EL1_Type» => exact UndefLaws.«respects_mg_DBGBVR_EL1_Type» hf l
    | «EDSCR2_Type» => exact UndefLaws.«respects_mg_EDSCR2_Type» hf l
    | «VTCR_EL2_Type» => exact UndefLaws.«respects_mg_VTCR_EL2_Type» hf l
    | «VTTBR_Type» => exact UndefLaws.«respects_mg_VTTBR_Type» hf l
    | «VTTBR_EL2_Type» => exact UndefLaws.«respects_mg_VTTBR_EL2_Type» hf l
    | «DBGWCR_EL1_Type» => exact UndefLaws.«respects_mg_DBGWCR_EL1_Type» hf l
    | «DBGWVR_EL1_Type» => exact UndefLaws.«respects_mg_DBGWVR_EL1_Type» hf l
    | «POR_EL1_Type» => exact UndefLaws.«respects_mg_POR_EL1_Type» hf l
    | «POR_EL2_Type» => exact UndefLaws.«respects_mg_POR_EL2_Type» hf l
    | «POR_EL3_Type» => exact UndefLaws.«respects_mg_POR_EL3_Type» hf l
    | «POR_EL0_Type» => exact UndefLaws.«respects_mg_POR_EL0_Type» hf l
    | «MECID_P0_EL2_Type» => exact UndefLaws.«respects_mg_MECID_P0_EL2_Type» hf l
    | «VMECID_P_EL2_Type» => exact UndefLaws.«respects_mg_VMECID_P_EL2_Type» hf l
    | «MECID_A0_EL2_Type» => exact UndefLaws.«respects_mg_MECID_A0_EL2_Type» hf l
    | «MECID_A1_EL2_Type» => exact UndefLaws.«respects_mg_MECID_A1_EL2_Type» hf l
    | «MECID_P1_EL2_Type» => exact UndefLaws.«respects_mg_MECID_P1_EL2_Type» hf l
    | «MECID_RL_A_EL3_Type» => exact UndefLaws.«respects_mg_MECID_RL_A_EL3_Type» hf l
    | «S2PIR_EL2_Type» => exact UndefLaws.«respects_mg_S2PIR_EL2_Type» hf l
    | «VSTCR_EL2_Type» => exact UndefLaws.«respects_mg_VSTCR_EL2_Type» hf l
    | «VSTTBR_EL2_Type» => exact UndefLaws.«respects_mg_VSTTBR_EL2_Type» hf l
    | «S2POR_EL1_Type» => exact UndefLaws.«respects_mg_S2POR_EL1_Type» hf l
    | «VMECID_A_EL2_Type» => exact UndefLaws.«respects_mg_VMECID_A_EL2_Type» hf l
    | «RCWMASK_EL1_Type» => exact UndefLaws.«respects_mg_RCWMASK_EL1_Type» hf l
    | «RCWSMASK_EL1_Type» => exact UndefLaws.«respects_mg_RCWSMASK_EL1_Type» hf l
    | «VNCR_EL2_Type» => exact UndefLaws.«respects_mg_VNCR_EL2_Type» hf l
    | «HFGITR_EL2_Type» => exact UndefLaws.«respects_mg_HFGITR_EL2_Type» hf l
    | «DISR_EL1_Type» => exact UndefLaws.«respects_mg_DISR_EL1_Type» hf l
    | «DISR_Type» => exact UndefLaws.«respects_mg_DISR_Type» hf l
    | «VDFSR_Type» => exact UndefLaws.«respects_mg_VDFSR_Type» hf l
    | «VSESR_EL2_Type» => exact UndefLaws.«respects_mg_VSESR_EL2_Type» hf l
    | «VDISR_EL2_Type» => exact UndefLaws.«respects_mg_VDISR_EL2_Type» hf l
    | «VDISR_Type» => exact UndefLaws.«respects_mg_VDISR_Type» hf l
    | «RVBAR_EL1_Type» => exact UndefLaws.«respects_mg_RVBAR_EL1_Type» hf l
    | «RVBAR_EL2_Type» => exact UndefLaws.«respects_mg_RVBAR_EL2_Type» hf l
    | «RVBAR_EL3_Type» => exact UndefLaws.«respects_mg_RVBAR_EL3_Type» hf l
    | «AMCIDR0_Type» => exact UndefLaws.«respects_mg_AMCIDR0_Type» hf l
    | «AMCIDR1_Type» => exact UndefLaws.«respects_mg_AMCIDR1_Type» hf l
    | «AMCIDR2_Type» => exact UndefLaws.«respects_mg_AMCIDR2_Type» hf l
    | «AMCIDR3_Type» => exact UndefLaws.«respects_mg_AMCIDR3_Type» hf l
    | «AMDEVTYPE_Type» => exact UndefLaws.«respects_mg_AMDEVTYPE_Type» hf l
    | «AMPIDR0_Type» => exact UndefLaws.«respects_mg_AMPIDR0_Type» hf l
    | «AMPIDR1_Type» => exact UndefLaws.«respects_mg_AMPIDR1_Type» hf l
    | «AMPIDR2_Type» => exact UndefLaws.«respects_mg_AMPIDR2_Type» hf l
    | «AMPIDR3_Type» => exact UndefLaws.«respects_mg_AMPIDR3_Type» hf l
    | «AMPIDR4_Type» => exact UndefLaws.«respects_mg_AMPIDR4_Type» hf l
    | «CNTEL0ACR_Type» => exact UndefLaws.«respects_mg_CNTEL0ACR_Type» hf l
    | «CNTID_Type» => exact UndefLaws.«respects_mg_CNTID_Type» hf l
    | «CNTNSAR_Type» => exact UndefLaws.«respects_mg_CNTNSAR_Type» hf l
    | «CNTSR_Type» => exact UndefLaws.«respects_mg_CNTSR_Type» hf l
    | «CTIAUTHSTATUS_Type» => exact UndefLaws.«respects_mg_CTIAUTHSTATUS_Type» hf l
    | «CTICIDR0_Type» => exact UndefLaws.«respects_mg_CTICIDR0_Type» hf l
    | «CTICIDR1_Type» => exact UndefLaws.«respects_mg_CTICIDR1_Type» hf l
    | «CTICIDR2_Type» => exact UndefLaws.«respects_mg_CTICIDR2_Type» hf l
    | «CTICIDR3_Type» => exact UndefLaws.«respects_mg_CTICIDR3_Type» hf l
    | «CTICONTROL_Type» => exact UndefLaws.«respects_mg_CTICONTROL_Type» hf l
    | «CTIDEVCTL_Type» => exact UndefLaws.«respects_mg_CTIDEVCTL_Type» hf l
    | «CTIDEVID_Type» => exact UndefLaws.«respects_mg_CTIDEVID_Type» hf l
    | «CTIDEVTYPE_Type» => exact UndefLaws.«respects_mg_CTIDEVTYPE_Type» hf l
    | «CTIITCTRL_Type» => exact UndefLaws.«respects_mg_CTIITCTRL_Type» hf l
    | «CTILAR_Type» => exact UndefLaws.«respects_mg_CTILAR_Type» hf l
    | «CTILSR_Type» => exact UndefLaws.«respects_mg_CTILSR_Type» hf l
    | «CTIPIDR0_Type» => exact UndefLaws.«respects_mg_CTIPIDR0_Type» hf l
    | «CTIPIDR1_Type» => exact UndefLaws.«respects_mg_CTIPIDR1_Type» hf l
    | «CTIPIDR2_Type» => exact UndefLaws.«respects_mg_CTIPIDR2_Type» hf l
    | «CTIPIDR3_Type» => exact UndefLaws.«respects_mg_CTIPIDR3_Type» hf l
    | «CTIPIDR4_Type» => exact UndefLaws.«respects_mg_CTIPIDR4_Type» hf l
    | «DBGDEVID1_Type» => exact UndefLaws.«respects_mg_DBGDEVID1_Type» hf l
    | «DBGDIDR_Type» => exact UndefLaws.«respects_mg_DBGDIDR_Type» hf l
    | «EDAA32PFR_Type» => exact UndefLaws.«respects_mg_EDAA32PFR_Type» hf l
    | «EDCIDR0_Type» => exact UndefLaws.«respects_mg_EDCIDR0_Type» hf l
    | «EDCIDR1_Type» => exact UndefLaws.«respects_mg_EDCIDR1_Type» hf l
    | «EDCIDR2_Type» => exact UndefLaws.«respects_mg_EDCIDR2_Type» hf l
    | «EDCIDR3_Type» => exact UndefLaws.«respects_mg_EDCIDR3_Type» hf l
    | «EDDEVID_Type» => exact UndefLaws.«respects_mg_EDDEVID_Type» hf l
    | «EDDEVID1_Type» => exact UndefLaws.«respects_mg_EDDEVID1_Type» hf l
    | «EDDEVTYPE_Type» => exact UndefLaws.«respects_mg_EDDEVTYPE_Type» hf l
    | «EDDFR_Type» => exact UndefLaws.«respects_mg_EDDFR_Type» hf l
    | «EDDFR1_Type» => exact UndefLaws.«respects_mg_EDDFR1_Type» hf l
    | «EDHSR_Type» => exact UndefLaws.«respects_mg_EDHSR_Type» hf l
    | «EDITCTRL_Type» => exact UndefLaws.«respects_mg_EDITCTRL_Type» hf l
    | «EDLAR_Type» => exact UndefLaws.«respects_mg_EDLAR_Type» hf l
    | «EDLSR_Type» => exact UndefLaws.«respects_mg_EDLSR_Type» hf l
    | «EDPCSR_Type» => exact UndefLaws.«respects_mg_EDPCSR_Type» hf l
    | «EDPFR_Type» => exact UndefLaws.«respects_mg_EDPFR_Type» hf l
    | «EDPIDR0_Type» => exact UndefLaws.«respects_mg_EDPIDR0_Type» hf l
    | «EDPIDR1_Type» => exact UndefLaws.«respects_mg_EDPIDR1_Type» hf l
    | «EDPIDR2_Type» => exact UndefLaws.«respects_mg_EDPIDR2_Type» hf l
    | «EDPIDR3_Type» => exact UndefLaws.«respects_mg_EDPIDR3_Type» hf l
    | «EDPIDR4_Type» => exact UndefLaws.«respects_mg_EDPIDR4_Type» hf l
    | «EDPRCR_Type» => exact UndefLaws.«respects_mg_EDPRCR_Type» hf l
    | «EDPRSR_Type» => exact UndefLaws.«respects_mg_EDPRSR_Type» hf l
    | «EDRCR_Type» => exact UndefLaws.«respects_mg_EDRCR_Type» hf l
    | «EDVIDSR_Type» => exact UndefLaws.«respects_mg_EDVIDSR_Type» hf l
    | «GICC_ABPR_Type» => exact UndefLaws.«respects_mg_GICC_ABPR_Type» hf l
    | «GICC_AEOIR_Type» => exact UndefLaws.«respects_mg_GICC_AEOIR_Type» hf l
    | «GICC_AHPPIR_Type» => exact UndefLaws.«respects_mg_GICC_AHPPIR_Type» hf l
    | «GICC_AIAR_Type» => exact UndefLaws.«respects_mg_GICC_AIAR_Type» hf l
    | «GICC_BPR_Type» => exact UndefLaws.«respects_mg_GICC_BPR_Type» hf l
    | «GICC_DIR_Type» => exact UndefLaws.«respects_mg_GICC_DIR_Type» hf l
    | «GICC_EOIR_Type» => exact UndefLaws.«respects_mg_GICC_EOIR_Type» hf l
    | «GICC_HPPIR_Type» => exact UndefLaws.«respects_mg_GICC_HPPIR_Type» hf l
    | «GICC_IAR_Type» => exact UndefLaws.«respects_mg_GICC_IAR_Type» hf l
    | «GICC_PMR_Type» => exact UndefLaws.«respects_mg_GICC_PMR_Type» hf l
    | «GICC_RPR_Type» => exact UndefLaws.«respects_mg_GICC_RPR_Type» hf l
    | «GICC_STATUSR_Type» => exact UndefLaws.«respects_mg_GICC_STATUSR_Type» hf l
    | «GICD_CLRSPI_NSR_Type» => exact UndefLaws.«respects_mg_GICD_CLRSPI_NSR_Type» hf l
    | «GICD_CLRSPI_SR_Type» => exact UndefLaws.«respects_mg_GICD_CLRSPI_SR_Type» hf l
    | «GICD_CTLR_Type» => exact UndefLaws.«respects_mg_GICD_CTLR_Type» hf l
    | «GICD_IIDR_Type» => exact UndefLaws.«respects_mg_GICD_IIDR_Type» hf l
    | «GICD_SETSPI_NSR_Type» => exact UndefLaws.«respects_mg_GICD_SETSPI_NSR_Type» hf l
    | «GICD_SETSPI_SR_Type» => exact UndefLaws.«respects_mg_GICD_SETSPI_SR_Type» hf l
    | «GICD_SGIR_Type» => exact UndefLaws.«respects_mg_GICD_SGIR_Type» hf l
    | «GICD_STATUSR_Type» => exact UndefLaws.«respects_mg_GICD_STATUSR_Type» hf l
    | «GICD_TYPER2_Type» => exact UndefLaws.«respects_mg_GICD_TYPER2_Type» hf l
    | «GICH_EISR_Type» => exact UndefLaws.«respects_mg_GICH_EISR_Type» hf l
    | «GICH_ELRSR_Type» => exact UndefLaws.«respects_mg_GICH_ELRSR_Type» hf l
    | «GICH_HCR_Type» => exact UndefLaws.«respects_mg_GICH_HCR_Type» hf l
    | «GICH_MISR_Type» => exact UndefLaws.«respects_mg_GICH_MISR_Type» hf l
    | «GICH_VMCR_Type» => exact UndefLaws.«respects_mg_GICH_VMCR_Type» hf l
    | «GICH_VTR_Type» => exact UndefLaws.«respects_mg_GICH_VTR_Type» hf l
    | «GICM_CLRSPI_NSR_Type» => exact UndefLaws.«respects_mg_GICM_CLRSPI_NSR_Type» hf l
    | «GICM_CLRSPI_SR_Type» => exact UndefLaws.«respects_mg_GICM_CLRSPI_SR_Type» hf l
    | «GICM_IIDR_Type» => exact UndefLaws.«respects_mg_GICM_IIDR_Type» hf l
    | «GICM_SETSPI_NSR_Type» => exact UndefLaws.«respects_mg_GICM_SETSPI_NSR_Type» hf l
    | «GICM_SETSPI_SR_Type» => exact UndefLaws.«respects_mg_GICM_SETSPI_SR_Type» hf l
    | «GICM_TYPER_Type» => exact UndefLaws.«respects_mg_GICM_TYPER_Type» hf l
    | «GICR_CLRLPIR_Type» => exact UndefLaws.«respects_mg_GICR_CLRLPIR_Type» hf l
    | «GICR_CTLR_Type» => exact UndefLaws.«respects_mg_GICR_CTLR_Type» hf l
    | «GICR_IIDR_Type» => exact UndefLaws.«respects_mg_GICR_IIDR_Type» hf l
    | «GICR_INMIR0_Type» => exact UndefLaws.«respects_mg_GICR_INMIR0_Type» hf l
    | «GICR_INVALLR_Type» => exact UndefLaws.«respects_mg_GICR_INVALLR_Type» hf l
    | «GICR_INVLPIR_Type» => exact UndefLaws.«respects_mg_GICR_INVLPIR_Type» hf l
    | «GICR_ISENABLER0_Type» => exact UndefLaws.«respects_mg_GICR_ISENABLER0_Type» hf l
    | «GICR_MPAMIDR_Type» => exact UndefLaws.«respects_mg_GICR_MPAMIDR_Type» hf l
    | «GICR_PARTIDR_Type» => exact UndefLaws.«respects_mg_GICR_PARTIDR_Type» hf l
    | «GICR_PENDBASER_Type» => exact UndefLaws.«respects_mg_GICR_PENDBASER_Type» hf l
    | «GICR_PROPBASER_Type» => exact UndefLaws.«respects_mg_GICR_PROPBASER_Type» hf l
    | «GICR_SETLPIR_Type» => exact UndefLaws.«respects_mg_GICR_SETLPIR_Type» hf l
    | «GICR_STATUSR_Type» => exact UndefLaws.«respects_mg_GICR_STATUSR_Type» hf l
    | «GICR_SYNCR_Type» => exact UndefLaws.«respects_mg_GICR_SYNCR_Type» hf l
    | «GICR_VPENDBASER_Type» => exact UndefLaws.«respects_mg_GICR_VPENDBASER_Type» hf l
    | «GICR_VPROPBASER_Type» => exact UndefLaws.«respects_mg_GICR_VPROPBASER_Type» hf l
    | «GICR_VSGIPENDR_Type» => exact UndefLaws.«respects_mg_GICR_VSGIPENDR_Type» hf l
    | «GICR_VSGIR_Type» => exact UndefLaws.«respects_mg_GICR_VSGIR_Type» hf l
    | «GICR_WAKER_Type» => exact UndefLaws.«respects_mg_GICR_WAKER_Type» hf l
    | «GICV_ABPR_Type» => exact UndefLaws.«respects_mg_GICV_ABPR_Type» hf l
    | «GICV_AEOIR_Type» => exact UndefLaws.«respects_mg_GICV_AEOIR_Type» hf l
    | «GICV_AHPPIR_Type» => exact UndefLaws.«respects_mg_GICV_AHPPIR_Type» hf l
    | «GICV_AIAR_Type» => exact UndefLaws.«respects_mg_GICV_AIAR_Type» hf l
    | «GICV_BPR_Type» => exact UndefLaws.«respects_mg_GICV_BPR_Type» hf l
    | «GICV_CTLR_Type» => exact UndefLaws.«respects_mg_GICV_CTLR_Type» hf l
    | «GICV_DIR_Type» => exact UndefLaws.«respects_mg_GICV_DIR_Type» hf l
    | «GICV_EOIR_Type» => exact UndefLaws.«respects_mg_GICV_EOIR_Type» hf l
    | «GICV_HPPIR_Type» => exact UndefLaws.«respects_mg_GICV_HPPIR_Type» hf l
    | «GICV_IAR_Type» => exact UndefLaws.«respects_mg_GICV_IAR_Type» hf l
    | «GICV_PMR_Type» => exact UndefLaws.«respects_mg_GICV_PMR_Type» hf l
    | «GICV_RPR_Type» => exact UndefLaws.«respects_mg_GICV_RPR_Type» hf l
    | «GICV_STATUSR_Type» => exact UndefLaws.«respects_mg_GICV_STATUSR_Type» hf l
    | «GITS_CBASER_Type» => exact UndefLaws.«respects_mg_GITS_CBASER_Type» hf l
    | «GITS_CREADR_Type» => exact UndefLaws.«respects_mg_GITS_CREADR_Type» hf l
    | «GITS_CTLR_Type» => exact UndefLaws.«respects_mg_GITS_CTLR_Type» hf l
    | «GITS_CWRITER_Type» => exact UndefLaws.«respects_mg_GITS_CWRITER_Type» hf l
    | «GITS_IIDR_Type» => exact UndefLaws.«respects_mg_GITS_IIDR_Type» hf l
    | «GITS_MPAMIDR_Type» => exact UndefLaws.«respects_mg_GITS_MPAMIDR_Type» hf l
    | «GITS_MPIDR_Type» => exact UndefLaws.«respects_mg_GITS_MPIDR_Type» hf l
    | «GITS_PARTIDR_Type» => exact UndefLaws.«respects_mg_GITS_PARTIDR_Type» hf l
    | «GITS_SGIR_Type» => exact UndefLaws.«respects_mg_GITS_SGIR_Type» hf l
    | «GITS_STATUSR_Type» => exact UndefLaws.«respects_mg_GITS_STATUSR_Type» hf l
    | «GITS_TYPER_Type» => exact UndefLaws.«respects_mg_GITS_TYPER_Type» hf l
    | «ICC_MCTLR_Type» => exact UndefLaws.«respects_mg_ICC_MCTLR_Type» hf l
    | «ICC_MGRPEN1_Type» => exact UndefLaws.«respects_mg_ICC_MGRPEN1_Type» hf l
    | «ICC_MSRE_Type» => exact UndefLaws.«respects_mg_ICC_MSRE_Type» hf l
    | «PMAUTHSTATUS_Type» => exact UndefLaws.«respects_mg_PMAUTHSTATUS_Type» hf l
    | «PMCFGR_Type» => exact UndefLaws.«respects_mg_PMCFGR_Type» hf l
    | «PMCGCR0_Type» => exact UndefLaws.«respects_mg_PMCGCR0_Type» hf l
    | «PMCIDR0_Type» => exact UndefLaws.«respects_mg_PMCIDR0_Type» hf l
    | «PMCIDR1_Type» => exact UndefLaws.«respects_mg_PMCIDR1_Type» hf l
    | «PMCIDR2_Type» => exact UndefLaws.«respects_mg_PMCIDR2_Type» hf l
    | «PMCIDR3_Type» => exact UndefLaws.«respects_mg_PMCIDR3_Type» hf l
    | «PMDEVID_Type» => exact UndefLaws.«respects_mg_PMDEVID_Type» hf l
    | «PMDEVTYPE_Type» => exact UndefLaws.«respects_mg_PMDEVTYPE_Type» hf l
    | «PMIIDR_Type» => exact UndefLaws.«respects_mg_PMIIDR_Type» hf l
    | «PMITCTRL_Type» => exact UndefLaws.«respects_mg_PMITCTRL_Type» hf l
    | «PMLAR_Type» => exact UndefLaws.«respects_mg_PMLAR_Type» hf l
    | «PMLSR_Type» => exact UndefLaws.«respects_mg_PMLSR_Type» hf l
    | «PMMIR_Type» => exact UndefLaws.«respects_mg_PMMIR_Type» hf l
    | «PMPCSCTL_Type» => exact UndefLaws.«respects_mg_PMPCSCTL_Type» hf l
    | «PMPCSR_Type» => exact UndefLaws.«respects_mg_PMPCSR_Type» hf l
    | «PMPIDR0_Type» => exact UndefLaws.«respects_mg_PMPIDR0_Type» hf l
    | «PMPIDR1_Type» => exact UndefLaws.«respects_mg_PMPIDR1_Type» hf l
    | «PMPIDR2_Type» => exact UndefLaws.«respects_mg_PMPIDR2_Type» hf l
    | «PMPIDR3_Type» => exact UndefLaws.«respects_mg_PMPIDR3_Type» hf l
    | «PMPIDR4_Type» => exact UndefLaws.«respects_mg_PMPIDR4_Type» hf l
    | «PMVCIDSR_Type» => exact UndefLaws.«respects_mg_PMVCIDSR_Type» hf l
    | «PMVIDSR_Type» => exact UndefLaws.«respects_mg_PMVIDSR_Type» hf l
    | «AMCFGR_EL0_Type» => exact UndefLaws.«respects_mg_AMCFGR_EL0_Type» hf l
    | «AMCFGR_Type» => exact UndefLaws.«respects_mg_AMCFGR_Type» hf l
    | «AMCGCR_EL0_Type» => exact UndefLaws.«respects_mg_AMCGCR_EL0_Type» hf l
    | «AMCGCR_Type» => exact UndefLaws.«respects_mg_AMCGCR_Type» hf l
    | «AMCNTENCLR0_EL0_Type» => exact UndefLaws.«respects_mg_AMCNTENCLR0_EL0_Type» hf l
    | «AMCNTENCLR0_Type» => exact UndefLaws.«respects_mg_AMCNTENCLR0_Type» hf l
    | «AMCNTENCLR1_EL0_Type» => exact UndefLaws.«respects_mg_AMCNTENCLR1_EL0_Type» hf l
    | «AMCNTENCLR1_Type» => exact UndefLaws.«respects_mg_AMCNTENCLR1_Type» hf l
    | «AMCNTENSET0_EL0_Type» => exact UndefLaws.«respects_mg_AMCNTENSET0_EL0_Type» hf l
    | «AMCNTENSET0_Type» => exact UndefLaws.«respects_mg_AMCNTENSET0_Type» hf l
    | «AMCNTENSET1_EL0_Type» => exact UndefLaws.«respects_mg_AMCNTENSET1_EL0_Type» hf l
    | «AMCNTENSET1_Type» => exact UndefLaws.«respects_mg_AMCNTENSET1_Type» hf l
    | «AMCR_EL0_Type» => exact UndefLaws.«respects_mg_AMCR_EL0_Type» hf l
    | «AMCR_Type» => exact UndefLaws.«respects_mg_AMCR_Type» hf l
    | «AMUSERENR_EL0_Type» => exact UndefLaws.«respects_mg_AMUSERENR_EL0_Type» hf l
    | «AMUSERENR_Type» => exact UndefLaws.«respects_mg_AMUSERENR_Type» hf l
    | «CCSIDR2_EL1_Type» => exact UndefLaws.«respects_mg_CCSIDR2_EL1_Type» hf l
    | «CCSIDR2_Type» => exact UndefLaws.«respects_mg_CCSIDR2_Type» hf l
    | «CCSIDR_EL1_Type» => exact UndefLaws.«respects_mg_CCSIDR_EL1_Type» hf l
    | «CCSIDR_Type» => exact UndefLaws.«respects_mg_CCSIDR_Type» hf l
    | «CNTHCTL_Type» => exact UndefLaws.«respects_mg_CNTHCTL_Type» hf l
    | «CNTHPS_CTL_Type» => exact UndefLaws.«respects_mg_CNTHPS_CTL_Type» hf l
    | «CNTHVS_CTL_Type» => exact UndefLaws.«respects_mg_CNTHVS_CTL_Type» hf l
    | «CNTHV_CTL_Type» => exact UndefLaws.«respects_mg_CNTHV_CTL_Type» hf l
    | «CNTV_CTL_Type» => exact UndefLaws.«respects_mg_CNTV_CTL_Type» hf l
    | «CSSELR_Type» => exact UndefLaws.«respects_mg_CSSELR_Type» hf l
    | «CSSELR_EL1_Type» => exact UndefLaws.«respects_mg_CSSELR_EL1_Type» hf l
    | «CTR_Type» => exact UndefLaws.«respects_mg_CTR_Type» hf l
    | «DBGAUTHSTATUS_EL1_Type» => exact UndefLaws.«respects_mg_DBGAUTHSTATUS_EL1_Type» hf l
    | «DBGAUTHSTATUS_Type» => exact UndefLaws.«respects_mg_DBGAUTHSTATUS_Type» hf l
    | «DBGCLAIMCLR_EL1_Type» => exact UndefLaws.«respects_mg_DBGCLAIMCLR_EL1_Type» hf l
    | «DBGCLAIMCLR_Type» => exact UndefLaws.«respects_mg_DBGCLAIMCLR_Type» hf l
    | «DBGCLAIMSET_EL1_Type» => exact UndefLaws.«respects_mg_DBGCLAIMSET_EL1_Type» hf l
    | «DBGCLAIMSET_Type» => exact UndefLaws.«respects_mg_DBGCLAIMSET_Type» hf l
    | «MDCCINT_EL1_Type» => exact UndefLaws.«respects_mg_MDCCINT_EL1_Type» hf l
    | «DBGDCCINT_Type» => exact UndefLaws.«respects_mg_DBGDCCINT_Type» hf l
    | «MDRAR_EL1_Type» => exact UndefLaws.«respects_mg_MDRAR_EL1_Type» hf l
    | «DBGDRAR_Type» => exact UndefLaws.«respects_mg_DBGDRAR_Type» hf l
    | «DBGVCR32_EL2_Type» => exact UndefLaws.«respects_mg_DBGVCR32_EL2_Type» hf l
    | «DBGVCR_Type» => exact UndefLaws.«respects_mg_DBGVCR_Type» hf l
    | «ERRIDR_EL1_Type» => exact UndefLaws.«respects_mg_ERRIDR_EL1_Type» hf l
    | «ERRIDR_Type» => exact UndefLaws.«respects_mg_ERRIDR_Type» hf l
    | «ERRSELR_EL1_Type» => exact UndefLaws.«respects_mg_ERRSELR_EL1_Type» hf l
    | «ERRSELR_Type» => exact UndefLaws.«respects_mg_ERRSELR_Type» hf l
    | «RMR_EL2_Type» => exact UndefLaws.«respects_mg_RMR_EL2_Type» hf l
    | «HRMR_Type» => exact UndefLaws.«respects_mg_HRMR_Type» hf l
    | «HSTR_EL2_Type» => exact UndefLaws.«respects_mg_HSTR_EL2_Type» hf l
    | «HSTR_Type» => exact UndefLaws.«respects_mg_HSTR_Type» hf l
    | «HTCR_Type» => exact UndefLaws.«respects_mg_HTCR_Type» hf l
    | «TRFCR_EL2_Type» => exact UndefLaws.«respects_mg_TRFCR_EL2_Type» hf l
    | «HTRFCR_Type» => exact UndefLaws.«respects_mg_HTRFCR_Type» hf l
    | «ICC_ASGI1R_EL1_Type» => exact UndefLaws.«respects_mg_ICC_ASGI1R_EL1_Type» hf l
    | «ICC_ASGI1R_Type» => exact UndefLaws.«respects_mg_ICC_ASGI1R_Type» hf l
    | «ICC_BPR0_EL1_Type» => exact UndefLaws.«respects_mg_ICC_BPR0_EL1_Type» hf l
    | «ICC_BPR0_Type» => exact UndefLaws.«respects_mg_ICC_BPR0_Type» hf l
    | «ICC_BPR1_EL1_Type» => exact UndefLaws.«respects_mg_ICC_BPR1_EL1_Type» hf l
    | «ICC_BPR1_Type» => exact UndefLaws.«respects_mg_ICC_BPR1_Type» hf l
    | «ICC_CTLR_EL1_Type» => exact UndefLaws.«respects_mg_ICC_CTLR_EL1_Type» hf l
    | «ICC_CTLR_Type» => exact UndefLaws.«respects_mg_ICC_CTLR_Type» hf l
    | «ICC_DIR_EL1_Type» => exact UndefLaws.«respects_mg_ICC_DIR_EL1_Type» hf l
    | «ICC_DIR_Type» => exact UndefLaws.«respects_mg_ICC_DIR_Type» hf l
    | «ICC_EOIR0_EL1_Type» => exact UndefLaws.«respects_mg_ICC_EOIR0_EL1_Type» hf l
    | «ICC_EOIR0_Type» => exact UndefLaws.«respects_mg_ICC_EOIR0_Type» hf l
    | «ICC_EOIR1_EL1_Type» => exact UndefLaws.«respects_mg_ICC_EOIR1_EL1_Type» hf l
    | «ICC_EOIR1_Type» => exact UndefLaws.«respects_mg_ICC_EOIR1_Type» hf l
    | «ICC_HPPIR0_EL1_Type» => exact UndefLaws.«respects_mg_ICC_HPPIR0_EL1_Type» hf l
    | «ICC_HPPIR0_Type» => exact UndefLaws.«respects_mg_ICC_HPPIR0_Type» hf l
    | «ICC_HPPIR1_EL1_Type» => exact UndefLaws.«respects_mg_ICC_HPPIR1_EL1_Type» hf l
    | «ICC_HPPIR1_Type» => exact UndefLaws.«respects_mg_ICC_HPPIR1_Type» hf l
    | «ICC_SRE_EL2_Type» => exact UndefLaws.«respects_mg_ICC_SRE_EL2_Type» hf l
    | «ICC_HSRE_Type» => exact UndefLaws.«respects_mg_ICC_HSRE_Type» hf l
    | «ICC_IAR0_EL1_Type» => exact UndefLaws.«respects_mg_ICC_IAR0_EL1_Type» hf l
    | «ICC_IAR0_Type» => exact UndefLaws.«respects_mg_ICC_IAR0_Type» hf l
    | «ICC_IAR1_EL1_Type» => exact UndefLaws.«respects_mg_ICC_IAR1_EL1_Type» hf l
    | «ICC_IAR1_Type» => exact UndefLaws.«respects_mg_ICC_IAR1_Type» hf l
    | «ICC_IGRPEN0_EL1_Type» => exact UndefLaws.«respects_mg_ICC_IGRPEN0_EL1_Type» hf l
    | «ICC_IGRPEN0_Type» => exact UndefLaws.«respects_mg_ICC_IGRPEN0_Type» hf l
    | «ICC_IGRPEN1_EL1_Type» => exact UndefLaws.«respects_mg_ICC_IGRPEN1_EL1_Type» hf l
    | «ICC_IGRPEN1_Type» => exact UndefLaws.«respects_mg_ICC_IGRPEN1_Type» hf l
    | «ICC_PMR_Type» => exact UndefLaws.«respects_mg_ICC_PMR_Type» hf l
    | «ICC_RPR_EL1_Type» => exact UndefLaws.«respects_mg_ICC_RPR_EL1_Type» hf l
    | «ICC_RPR_Type» => exact UndefLaws.«respects_mg_ICC_RPR_Type» hf l
    | «ICC_SGI0R_EL1_Type» => exact UndefLaws.«respects_mg_ICC_SGI0R_EL1_Type» hf l
    | «ICC_SGI0R_Type» => exact UndefLaws.«respects_mg_ICC_SGI0R_Type» hf l
    | «ICC_SGI1R_EL1_Type» => exact UndefLaws.«respects_mg_ICC_SGI1R_EL1_Type» hf l
    | «ICC_SGI1R_Type» => exact UndefLaws.«respects_mg_ICC_SGI1R_Type» hf l
    | «ICC_SRE_EL1_Type» => exact UndefLaws.«respects_mg_ICC_SRE_EL1_Type» hf l
    | «ICC_SRE_Type» => exact UndefLaws.«respects_mg_ICC_SRE_Type» hf l
    | «ICH_EISR_EL2_Type» => exact UndefLaws.«respects_mg_ICH_EISR_EL2_Type» hf l
    | «ICH_EISR_Type» => exact UndefLaws.«respects_mg_ICH_EISR_Type» hf l
    | «ICH_ELRSR_EL2_Type» => exact UndefLaws.«respects_mg_ICH_ELRSR_EL2_Type» hf l
    | «ICH_ELRSR_Type» => exact UndefLaws.«respects_mg_ICH_ELRSR_Type» hf l
    | «ICH_HCR_EL2_Type» => exact UndefLaws.«respects_mg_ICH_HCR_EL2_Type» hf l
    | «ICH_HCR_Type» => exact UndefLaws.«respects_mg_ICH_HCR_Type» hf l
    | «ICH_MISR_EL2_Type» => exact UndefLaws.«respects_mg_ICH_MISR_EL2_Type» hf l
    | «ICH_MISR_Type» => exact UndefLaws.«respects_mg_ICH_MISR_Type» hf l
    | «ICH_VMCR_EL2_Type» => exact UndefLaws.«respects_mg_ICH_VMCR_EL2_Type» hf l
    | «ICH_VMCR_Type» => exact UndefLaws.«respects_mg_ICH_VMCR_Type» hf l
    | «ICH_VTR_EL2_Type» => exact UndefLaws.«respects_mg_ICH_VTR_EL2_Type» hf l
    | «ICH_VTR_Type» => exact UndefLaws.«respects_mg_ICH_VTR_Type» hf l
    | «ICV_BPR0_EL1_Type» => exact UndefLaws.«respects_mg_ICV_BPR0_EL1_Type» hf l
    | «ICV_BPR0_Type» => exact UndefLaws.«respects_mg_ICV_BPR0_Type» hf l
    | «ICV_BPR1_EL1_Type» => exact UndefLaws.«respects_mg_ICV_BPR1_EL1_Type» hf l
    | «ICV_BPR1_Type» => exact UndefLaws.«respects_mg_ICV_BPR1_Type» hf l
    | «ICV_CTLR_EL1_Type» => exact UndefLaws.«respects_mg_ICV_CTLR_EL1_Type» hf l
    | «ICV_CTLR_Type» => exact UndefLaws.«respects_mg_ICV_CTLR_Type» hf l
    | «ICV_DIR_EL1_Type» => exact UndefLaws.«respects_mg_ICV_DIR_EL1_Type» hf l
    | «ICV_DIR_Type» => exact UndefLaws.«respects_mg_ICV_DIR_Type» hf l
    | «ICV_EOIR0_EL1_Type» => exact UndefLaws.«respects_mg_ICV_EOIR0_EL1_Type» hf l
    | «ICV_EOIR0_Type» => exact UndefLaws.«respects_mg_ICV_EOIR0_Type» hf l
    | «ICV_EOIR1_EL1_Type» => exact UndefLaws.«respects_mg_ICV_EOIR1_EL1_Type» hf l
    | «ICV_EOIR1_Type» => exact UndefLaws.«respects_mg_ICV_EOIR1_Type» hf l
    | «ICV_HPPIR0_EL1_Type» => exact UndefLaws.«respects_mg_ICV_HPPIR0_EL1_Type» hf l
    | «ICV_HPPIR0_Type» => exact UndefLaws.«respects_mg_ICV_HPPIR0_Type» hf l
    | «ICV_HPPIR1_EL1_Type» => exact UndefLaws.«respects_mg_ICV_HPPIR1_EL1_Type» hf l
    | «ICV_HPPIR1_Type» => exact UndefLaws.«respects_mg_ICV_HPPIR1_Type» hf l
    | «ICV_IAR0_EL1_Type» => exact UndefLaws.«respects_mg_ICV_IAR0_EL1_Type» hf l
    | «ICV_IAR0_Type» => exact UndefLaws.«respects_mg_ICV_IAR0_Type» hf l
    | «ICV_IAR1_EL1_Type» => exact UndefLaws.«respects_mg_ICV_IAR1_EL1_Type» hf l
    | «ICV_IAR1_Type» => exact UndefLaws.«respects_mg_ICV_IAR1_Type» hf l
    | «ICV_IGRPEN0_EL1_Type» => exact UndefLaws.«respects_mg_ICV_IGRPEN0_EL1_Type» hf l
    | «ICV_IGRPEN0_Type» => exact UndefLaws.«respects_mg_ICV_IGRPEN0_Type» hf l
    | «ICV_IGRPEN1_EL1_Type» => exact UndefLaws.«respects_mg_ICV_IGRPEN1_EL1_Type» hf l
    | «ICV_IGRPEN1_Type» => exact UndefLaws.«respects_mg_ICV_IGRPEN1_Type» hf l
    | «ICV_PMR_EL1_Type» => exact UndefLaws.«respects_mg_ICV_PMR_EL1_Type» hf l
    | «ICV_PMR_Type» => exact UndefLaws.«respects_mg_ICV_PMR_Type» hf l
    | «ICV_RPR_EL1_Type» => exact UndefLaws.«respects_mg_ICV_RPR_EL1_Type» hf l
    | «ICV_RPR_Type» => exact UndefLaws.«respects_mg_ICV_RPR_Type» hf l
    | «ID_DFR1_EL1_Type» => exact UndefLaws.«respects_mg_ID_DFR1_EL1_Type» hf l
    | «ID_DFR1_Type» => exact UndefLaws.«respects_mg_ID_DFR1_Type» hf l
    | «ID_ISAR0_EL1_Type» => exact UndefLaws.«respects_mg_ID_ISAR0_EL1_Type» hf l
    | «ID_ISAR0_Type» => exact UndefLaws.«respects_mg_ID_ISAR0_Type» hf l
    | «ID_ISAR5_EL1_Type» => exact UndefLaws.«respects_mg_ID_ISAR5_EL1_Type» hf l
    | «ID_ISAR5_Type» => exact UndefLaws.«respects_mg_ID_ISAR5_Type» hf l
    | «ID_MMFR5_EL1_Type» => exact UndefLaws.«respects_mg_ID_MMFR5_EL1_Type» hf l
    | «ID_MMFR5_Type» => exact UndefLaws.«respects_mg_ID_MMFR5_Type» hf l
    | «ID_PFR2_EL1_Type» => exact UndefLaws.«respects_mg_ID_PFR2_EL1_Type» hf l
    | «ID_PFR2_Type» => exact UndefLaws.«respects_mg_ID_PFR2_Type» hf l
    | «ISR_EL1_Type» => exact UndefLaws.«respects_mg_ISR_EL1_Type» hf l
    | «ISR_Type» => exact UndefLaws.«respects_mg_ISR_Type» hf l
    | «MPIDR_EL1_Type» => exact UndefLaws.«respects_mg_MPIDR_EL1_Type» hf l
    | «MPIDR_Type» => exact UndefLaws.«respects_mg_MPIDR_Type» hf l
    | «MVFR2_EL1_Type» => exact UndefLaws.«respects_mg_MVFR2_EL1_Type» hf l
    | «MVFR2_Type» => exact UndefLaws.«respects_mg_MVFR2_Type» hf l
    | «PAR_Type» => exact UndefLaws.«respects_mg_PAR_Type» hf l
    | «PMCNTEN_Type» => exact UndefLaws.«respects_mg_PMCNTEN_Type» hf l
    | «PMINTENSET_EL1_Type» => exact UndefLaws.«respects_mg_PMINTENSET_EL1_Type» hf l
    | «PMINTEN_Type» => exact UndefLaws.«respects_mg_PMINTEN_Type» hf l
    | «PMOVS_Type» => exact UndefLaws.«respects_mg_PMOVS_Type» hf l
    | «PMSELR_EL0_Type» => exact UndefLaws.«respects_mg_PMSELR_EL0_Type» hf l
    | «PMSELR_Type» => exact UndefLaws.«respects_mg_PMSELR_Type» hf l
    | «PMSWINC_EL0_Type» => exact UndefLaws.«respects_mg_PMSWINC_EL0_Type» hf l
    | «PMSWINC_Type» => exact UndefLaws.«respects_mg_PMSWINC_Type» hf l
    | «PMUSERENR_EL0_Type» => exact UndefLaws.«respects_mg_PMUSERENR_EL0_Type» hf l
    | «PMUSERENR_Type» => exact UndefLaws.«respects_mg_PMUSERENR_Type» hf l
    | «PRRR_Type» => exact UndefLaws.«respects_mg_PRRR_Type» hf l
    | «RMR_EL1_Type» => exact UndefLaws.«respects_mg_RMR_EL1_Type» hf l
    | «RMR_EL3_Type» => exact UndefLaws.«respects_mg_RMR_EL3_Type» hf l
    | «RMR_Type» => exact UndefLaws.«respects_mg_RMR_Type» hf l
    | «TRFCR_EL1_Type» => exact UndefLaws.«respects_mg_TRFCR_EL1_Type» hf l
    | «TRFCR_Type» => exact UndefLaws.«respects_mg_TRFCR_Type» hf l
    | «TTBCR2_Type» => exact UndefLaws.«respects_mg_TTBCR2_Type» hf l
    | «VMPIDR_EL2_Type» => exact UndefLaws.«respects_mg_VMPIDR_EL2_Type» hf l
    | «VMPIDR_Type» => exact UndefLaws.«respects_mg_VMPIDR_Type» hf l
    | «VPIDR_EL2_Type» => exact UndefLaws.«respects_mg_VPIDR_EL2_Type» hf l
    | «VPIDR_Type» => exact UndefLaws.«respects_mg_VPIDR_Type» hf l
    | «VTCR_Type» => exact UndefLaws.«respects_mg_VTCR_Type» hf l
    | «DBGDEVID_Type» => exact UndefLaws.«respects_mg_DBGDEVID_Type» hf l
    | «FPSID_Type» => exact UndefLaws.«respects_mg_FPSID_Type» hf l
    | «ID_DFR0_EL1_Type» => exact UndefLaws.«respects_mg_ID_DFR0_EL1_Type» hf l
    | «TLBTR_Type» => exact UndefLaws.«respects_mg_TLBTR_Type» hf l
    | «CLIDR_Type» => exact UndefLaws.«respects_mg_CLIDR_Type» hf l
    | «ID_DFR0_Type» => exact UndefLaws.«respects_mg_ID_DFR0_Type» hf l
    | «ID_ISAR1_EL1_Type» => exact UndefLaws.«respects_mg_ID_ISAR1_EL1_Type» hf l
    | «ID_ISAR1_Type» => exact UndefLaws.«respects_mg_ID_ISAR1_Type» hf l
    | «ID_ISAR2_EL1_Type» => exact UndefLaws.«respects_mg_ID_ISAR2_EL1_Type» hf l
    | «ID_ISAR2_Type» => exact UndefLaws.«respects_mg_ID_ISAR2_Type» hf l
    | «ID_ISAR3_EL1_Type» => exact UndefLaws.«respects_mg_ID_ISAR3_EL1_Type» hf l
    | «ID_ISAR3_Type» => exact UndefLaws.«respects_mg_ID_ISAR3_Type» hf l
    | «ID_ISAR4_EL1_Type» => exact UndefLaws.«respects_mg_ID_ISAR4_EL1_Type» hf l
    | «ID_ISAR4_Type» => exact UndefLaws.«respects_mg_ID_ISAR4_Type» hf l
    | «ID_ISAR6_EL1_Type» => exact UndefLaws.«respects_mg_ID_ISAR6_EL1_Type» hf l
    | «ID_ISAR6_Type» => exact UndefLaws.«respects_mg_ID_ISAR6_Type» hf l
    | «ID_MMFR0_EL1_Type» => exact UndefLaws.«respects_mg_ID_MMFR0_EL1_Type» hf l
    | «ID_MMFR0_Type» => exact UndefLaws.«respects_mg_ID_MMFR0_Type» hf l
    | «ID_MMFR1_EL1_Type» => exact UndefLaws.«respects_mg_ID_MMFR1_EL1_Type» hf l
    | «ID_MMFR1_Type» => exact UndefLaws.«respects_mg_ID_MMFR1_Type» hf l
    | «ID_MMFR2_EL1_Type» => exact UndefLaws.«respects_mg_ID_MMFR2_EL1_Type» hf l
    | «ID_MMFR2_Type» => exact UndefLaws.«respects_mg_ID_MMFR2_Type» hf l
    | «ID_MMFR3_EL1_Type» => exact UndefLaws.«respects_mg_ID_MMFR3_EL1_Type» hf l
    | «ID_MMFR3_Type» => exact UndefLaws.«respects_mg_ID_MMFR3_Type» hf l
    | «ID_MMFR4_EL1_Type» => exact UndefLaws.«respects_mg_ID_MMFR4_EL1_Type» hf l
    | «ID_MMFR4_Type» => exact UndefLaws.«respects_mg_ID_MMFR4_Type» hf l
    | «ID_PFR0_EL1_Type» => exact UndefLaws.«respects_mg_ID_PFR0_EL1_Type» hf l
    | «ID_PFR0_Type» => exact UndefLaws.«respects_mg_ID_PFR0_Type» hf l
    | «ID_PFR1_EL1_Type» => exact UndefLaws.«respects_mg_ID_PFR1_EL1_Type» hf l
    | «ID_PFR1_Type» => exact UndefLaws.«respects_mg_ID_PFR1_Type» hf l
    | «MIDR_EL1_Type» => exact UndefLaws.«respects_mg_MIDR_EL1_Type» hf l
    | «MIDR_Type» => exact UndefLaws.«respects_mg_MIDR_Type» hf l
    | «MVFR0_EL1_Type» => exact UndefLaws.«respects_mg_MVFR0_EL1_Type» hf l
    | «MVFR0_Type» => exact UndefLaws.«respects_mg_MVFR0_Type» hf l
    | «MVFR1_EL1_Type» => exact UndefLaws.«respects_mg_MVFR1_EL1_Type» hf l
    | «MVFR1_Type» => exact UndefLaws.«respects_mg_MVFR1_Type» hf l
    | «NMRR_Type» => exact UndefLaws.«respects_mg_NMRR_Type» hf l
    | «PMCEID0_EL0_Type» => exact UndefLaws.«respects_mg_PMCEID0_EL0_Type» hf l
    | «PMCEID0_Type» => exact UndefLaws.«respects_mg_PMCEID0_Type» hf l
    | «PMCEID1_EL0_Type» => exact UndefLaws.«respects_mg_PMCEID1_EL0_Type» hf l
    | «PMCEID1_Type» => exact UndefLaws.«respects_mg_PMCEID1_Type» hf l
    | «PMCEID2_Type» => exact UndefLaws.«respects_mg_PMCEID2_Type» hf l
    | «PMCEID3_Type» => exact UndefLaws.«respects_mg_PMCEID3_Type» hf l
    | «ACCDATA_EL1_Type» => exact UndefLaws.«respects_mg_ACCDATA_EL1_Type» hf l
    | «AMCG1IDR_EL0_Type» => exact UndefLaws.«respects_mg_AMCG1IDR_EL0_Type» hf l
    | «BRBINFINJ_EL1_Type» => exact UndefLaws.«respects_mg_BRBINFINJ_EL1_Type» hf l
    | «CNTHPS_TVAL_EL2_Type» => exact UndefLaws.«respects_mg_CNTHPS_TVAL_EL2_Type» hf l
    | «CNTHP_TVAL_EL2_Type» => exact UndefLaws.«respects_mg_CNTHP_TVAL_EL2_Type» hf l
    | «CNTHVS_TVAL_EL2_Type» => exact UndefLaws.«respects_mg_CNTHVS_TVAL_EL2_Type» hf l
    | «CNTHV_TVAL_EL2_Type» => exact UndefLaws.«respects_mg_CNTHV_TVAL_EL2_Type» hf l
    | «CNTPS_TVAL_EL1_Type» => exact UndefLaws.«respects_mg_CNTPS_TVAL_EL1_Type» hf l
    | «CNTP_TVAL_EL0_Type» => exact UndefLaws.«respects_mg_CNTP_TVAL_EL0_Type» hf l
    | «CNTV_TVAL_EL0_Type» => exact UndefLaws.«respects_mg_CNTV_TVAL_EL0_Type» hf l
    | «DACR32_EL2_Type» => exact UndefLaws.«respects_mg_DACR32_EL2_Type» hf l
    | «DCZID_EL0_Type» => exact UndefLaws.«respects_mg_DCZID_EL0_Type» hf l
    | «GMID_EL1_Type» => exact UndefLaws.«respects_mg_GMID_EL1_Type» hf l
    | «HAFGRTR_EL2_Type» => exact UndefLaws.«respects_mg_HAFGRTR_EL2_Type» hf l
    | «HDFGRTR2_EL2_Type» => exact UndefLaws.«respects_mg_HDFGRTR2_EL2_Type» hf l
    | «HDFGRTR_EL2_Type» => exact UndefLaws.«respects_mg_HDFGRTR_EL2_Type» hf l
    | «HDFGWTR2_EL2_Type» => exact UndefLaws.«respects_mg_HDFGWTR2_EL2_Type» hf l
    | «HDFGWTR_EL2_Type» => exact UndefLaws.«respects_mg_HDFGWTR_EL2_Type» hf l
    | «HFGRTR2_EL2_Type» => exact UndefLaws.«respects_mg_HFGRTR2_EL2_Type» hf l
    | «HFGRTR_EL2_Type» => exact UndefLaws.«respects_mg_HFGRTR_EL2_Type» hf l
    | «HFGWTR2_EL2_Type» => exact UndefLaws.«respects_mg_HFGWTR2_EL2_Type» hf l
    | «HFGWTR_EL2_Type» => exact UndefLaws.«respects_mg_HFGWTR_EL2_Type» hf l
    | «ICC_CTLR_EL3_Type» => exact UndefLaws.«respects_mg_ICC_CTLR_EL3_Type» hf l
    | «ICC_IGRPEN1_EL3_Type» => exact UndefLaws.«respects_mg_ICC_IGRPEN1_EL3_Type» hf l
    | «ICC_NMIAR1_EL1_Type» => exact UndefLaws.«respects_mg_ICC_NMIAR1_EL1_Type» hf l
    | «ICC_SRE_EL3_Type» => exact UndefLaws.«respects_mg_ICC_SRE_EL3_Type» hf l
    | «ICV_NMIAR1_EL1_Type» => exact UndefLaws.«respects_mg_ICV_NMIAR1_EL1_Type» hf l
    | «ID_AA64ISAR0_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64ISAR0_EL1_Type» hf l
    | «ID_AA64ISAR2_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64ISAR2_EL1_Type» hf l
    | «ID_AA64MMFR0_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64MMFR0_EL1_Type» hf l
    | «ID_AA64MMFR2_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64MMFR2_EL1_Type» hf l
    | «ID_AA64MMFR3_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64MMFR3_EL1_Type» hf l
    | «ID_AA64MMFR4_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64MMFR4_EL1_Type» hf l
    | «ID_AA64PFR1_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64PFR1_EL1_Type» hf l
    | «ID_AA64PFR2_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64PFR2_EL1_Type» hf l
    | «ID_AA64SMFR0_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64SMFR0_EL1_Type» hf l
    | «ID_AA64ZFR0_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64ZFR0_EL1_Type» hf l
    | «LORC_EL1_Type» => exact UndefLaws.«respects_mg_LORC_EL1_Type» hf l
    | «LOREA_EL1_Type» => exact UndefLaws.«respects_mg_LOREA_EL1_Type» hf l
    | «LORID_EL1_Type» => exact UndefLaws.«respects_mg_LORID_EL1_Type» hf l
    | «LORN_EL1_Type» => exact UndefLaws.«respects_mg_LORN_EL1_Type» hf l
    | «LORSA_EL1_Type» => exact UndefLaws.«respects_mg_LORSA_EL1_Type» hf l
    | «MDSELR_EL1_Type» => exact UndefLaws.«respects_mg_MDSELR_EL1_Type» hf l
    | «MECIDR_EL2_Type» => exact UndefLaws.«respects_mg_MECIDR_EL2_Type» hf l
    | «OSLAR_EL1_Type» => exact UndefLaws.«respects_mg_OSLAR_EL1_Type» hf l
    | «PMBIDR_EL1_Type» => exact UndefLaws.«respects_mg_PMBIDR_EL1_Type» hf l
    | «PMECR_EL1_Type» => exact UndefLaws.«respects_mg_PMECR_EL1_Type» hf l
    | «PMMIR_EL1_Type» => exact UndefLaws.«respects_mg_PMMIR_EL1_Type» hf l
    | «PMSEVFR_EL1_Type» => exact UndefLaws.«respects_mg_PMSEVFR_EL1_Type» hf l
    | «PMSFCR_EL1_Type» => exact UndefLaws.«respects_mg_PMSFCR_EL1_Type» hf l
    | «PMSICR_EL1_Type» => exact UndefLaws.«respects_mg_PMSICR_EL1_Type» hf l
    | «PMSIRR_EL1_Type» => exact UndefLaws.«respects_mg_PMSIRR_EL1_Type» hf l
    | «PMSLATFR_EL1_Type» => exact UndefLaws.«respects_mg_PMSLATFR_EL1_Type» hf l
    | «PMSNEVFR_EL1_Type» => exact UndefLaws.«respects_mg_PMSNEVFR_EL1_Type» hf l
    | «PMSSCR_EL1_Type» => exact UndefLaws.«respects_mg_PMSSCR_EL1_Type» hf l
    | «PMUACR_EL1_Type» => exact UndefLaws.«respects_mg_PMUACR_EL1_Type» hf l
    | «PMXEVCNTR_EL0_Type» => exact UndefLaws.«respects_mg_PMXEVCNTR_EL0_Type» hf l
    | «PMZR_EL0_Type» => exact UndefLaws.«respects_mg_PMZR_EL0_Type» hf l
    | «SMIDR_EL1_Type» => exact UndefLaws.«respects_mg_SMIDR_EL1_Type» hf l
    | «SMPRI_EL1_Type» => exact UndefLaws.«respects_mg_SMPRI_EL1_Type» hf l
    | «SPMSELR_EL0_Type» => exact UndefLaws.«respects_mg_SPMSELR_EL0_Type» hf l
    | «PAR_EL1_Type» => exact UndefLaws.«respects_mg_PAR_EL1_Type» hf l
    | «AMDEVARCH_Type» => exact UndefLaws.«respects_mg_AMDEVARCH_Type» hf l
    | «AMEVTYPER0_EL0_Type» => exact UndefLaws.«respects_mg_AMEVTYPER0_EL0_Type» hf l
    | «AMIIDR_Type» => exact UndefLaws.«respects_mg_AMIIDR_Type» hf l
    | «CNTFID0_Type» => exact UndefLaws.«respects_mg_CNTFID0_Type» hf l
    | «CTIDEVARCH_Type» => exact UndefLaws.«respects_mg_CTIDEVARCH_Type» hf l
    | «EDDEVARCH_Type» => exact UndefLaws.«respects_mg_EDDEVARCH_Type» hf l
    | «GICD_TYPER_Type» => exact UndefLaws.«respects_mg_GICD_TYPER_Type» hf l
    | «ID_AA64DFR0_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64DFR0_EL1_Type» hf l
    | «ID_AA64DFR1_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64DFR1_EL1_Type» hf l
    | «ID_AA64ISAR1_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64ISAR1_EL1_Type» hf l
    | «ID_AA64MMFR1_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64MMFR1_EL1_Type» hf l
    | «ID_AA64PFR0_EL1_Type» => exact UndefLaws.«respects_mg_ID_AA64PFR0_EL1_Type» hf l
    | «PMCCNTR_EL0_Type» => exact UndefLaws.«respects_mg_PMCCNTR_EL0_Type» hf l
    | «PMBPTR_EL1_Type» => exact UndefLaws.«respects_mg_PMBPTR_EL1_Type» hf l
    | «PMSDSFR_EL1_Type» => exact UndefLaws.«respects_mg_PMSDSFR_EL1_Type» hf l
    | «BRBSRCINJ_EL1_Type» => exact UndefLaws.«respects_mg_BRBSRCINJ_EL1_Type» hf l
    | «BRBTGTINJ_EL1_Type» => exact UndefLaws.«respects_mg_BRBTGTINJ_EL1_Type» hf l
    | «MAIR0_Type» => exact UndefLaws.«respects_mg_MAIR0_Type» hf l
    | «MAIR1_Type» => exact UndefLaws.«respects_mg_MAIR1_Type» hf l
    | «HMAIR0_Type» => exact UndefLaws.«respects_mg_HMAIR0_Type» hf l
    | «HMAIR1_Type» => exact UndefLaws.«respects_mg_HMAIR1_Type» hf l
    | «DACR_Type» => exact UndefLaws.«respects_mg_DACR_Type» hf l
    | «DBGDTR_EL0_Type» => exact UndefLaws.«respects_mg_DBGDTR_EL0_Type» hf l
    | «DBGBCR_Type» => exact UndefLaws.«respects_mg_DBGBCR_Type» hf l
    | «DBGBVR_Type» => exact UndefLaws.«respects_mg_DBGBVR_Type» hf l
    | «DBGBXVR_Type» => exact UndefLaws.«respects_mg_DBGBXVR_Type» hf l
    | «DBGWCR_Type» => exact UndefLaws.«respects_mg_DBGWCR_Type» hf l
    | «DBGWVR_Type» => exact UndefLaws.«respects_mg_DBGWVR_Type» hf l
    | «PMOVSSET_Type» => exact UndefLaws.«respects_mg_PMOVSSET_Type» hf l
    | «PMCCNTR_Type» => exact UndefLaws.«respects_mg_PMCCNTR_Type» hf l
    | «ICH_LR_EL2_Type» => exact UndefLaws.«respects_mg_ICH_LR_EL2_Type» hf l
    | «SPMACCESSR_EL1_Type» => exact UndefLaws.«respects_mg_SPMACCESSR_EL1_Type» hf l
    | «ICH_AP1R_EL2_Type» => exact UndefLaws.«respects_mg_ICH_AP1R_EL2_Type» hf l
    | «PMEVCNTSVR_EL1_Type» => exact UndefLaws.«respects_mg_PMEVCNTSVR_EL1_Type» hf l
    | «ICH_AP0R_EL2_Type» => exact UndefLaws.«respects_mg_ICH_AP0R_EL2_Type» hf l
    | «ICC_AP1R_EL1_Type» => exact UndefLaws.«respects_mg_ICC_AP1R_EL1_Type» hf l
    | «PMCCNTSVR_EL1_Type» => exact UndefLaws.«respects_mg_PMCCNTSVR_EL1_Type» hf l
    | «SPMACCESSR_EL2_Type» => exact UndefLaws.«respects_mg_SPMACCESSR_EL2_Type» hf l
    | «PMICNTSVR_EL1_Type» => exact UndefLaws.«respects_mg_PMICNTSVR_EL1_Type» hf l
    | «PMIAR_EL1_Type» => exact UndefLaws.«respects_mg_PMIAR_EL1_Type» hf l
    | «RNDRRS_Type» => exact UndefLaws.«respects_mg_RNDRRS_Type» hf l
    | «SMPRIMAP_EL2_Type» => exact UndefLaws.«respects_mg_SMPRIMAP_EL2_Type» hf l
    | «RNDR_Type» => exact UndefLaws.«respects_mg_RNDR_Type» hf l
    | «ICV_AP1R_EL1_Type» => exact UndefLaws.«respects_mg_ICV_AP1R_EL1_Type» hf l
    | «SPMACCESSR_EL3_Type» => exact UndefLaws.«respects_mg_SPMACCESSR_EL3_Type» hf l
    | «CNTV_CVAL_Type» => exact UndefLaws.«respects_mg_CNTV_CVAL_Type» hf l
    | «AMEVCNTR1_EL0_Type» => exact UndefLaws.«respects_mg_AMEVCNTR1_EL0_Type» hf l
    | «AMEVCNTR0_Type» => exact UndefLaws.«respects_mg_AMEVCNTR0_Type» hf l
    | «AMEVCNTR1_Type» => exact UndefLaws.«respects_mg_AMEVCNTR1_Type» hf l
    | «AMEVCNTR0_EL0_Type» => exact UndefLaws.«respects_mg_AMEVCNTR0_EL0_Type» hf l
    | «AMEVTYPER1_EL0_Type» => exact UndefLaws.«respects_mg_AMEVTYPER1_EL0_Type» hf l
    | «ERXGSR_EL1_Type» => exact UndefLaws.«respects_mg_ERXGSR_EL1_Type» hf l
    | «BRBINF_EL1_Type» => exact UndefLaws.«respects_mg_BRBINF_EL1_Type» hf l
    | «BRBTGT_EL1_Type» => exact UndefLaws.«respects_mg_BRBTGT_EL1_Type» hf l
    | «BRBSRC_EL1_Type» => exact UndefLaws.«respects_mg_BRBSRC_EL1_Type» hf l
    | «DBGDTRTXext_Type» => exact UndefLaws.«respects_mg_DBGDTRTXext_Type» hf l
    | «DBGOSLAR_Type» => exact UndefLaws.«respects_mg_DBGOSLAR_Type» hf l
    | «DBGDTRRXext_Type» => exact UndefLaws.«respects_mg_DBGDTRRXext_Type» hf l
    | «ICH_AP1R_Type» => exact UndefLaws.«respects_mg_ICH_AP1R_Type» hf l
    | «ICH_AP0R_Type» => exact UndefLaws.«respects_mg_ICH_AP0R_Type» hf l
    | «ICH_LR_Type» => exact UndefLaws.«respects_mg_ICH_LR_Type» hf l
    | «PMINTENSET_Type» => exact UndefLaws.«respects_mg_PMINTENSET_Type» hf l
    | «DBGOSECCR_Type» => exact UndefLaws.«respects_mg_DBGOSECCR_Type» hf l
    | «DBGDTRRXint_Type» => exact UndefLaws.«respects_mg_DBGDTRRXint_Type» hf l
    | «DBGDTRTXint_Type» => exact UndefLaws.«respects_mg_DBGDTRTXint_Type» hf l
    | «ICH_LRC_Type» => exact UndefLaws.«respects_mg_ICH_LRC_Type» hf l
    | «AMEVTYPER0_Type» => exact UndefLaws.«respects_mg_AMEVTYPER0_Type» hf l
    | «AMEVTYPER1_Type» => exact UndefLaws.«respects_mg_AMEVTYPER1_Type» hf l
    | «Explicit_access_kind» => exact UndefLaws.«respects_mg_Explicit_access_kind» hf l
    | «MPAMinfo» => exact UndefLaws.«respects_mg_MPAMinfo» hf l
    | «MemoryAttributes» => exact UndefLaws.«respects_mg_MemoryAttributes» hf l
    | «FullAddress» => exact UndefLaws.«respects_mg_FullAddress» hf l
    | «GPCFRecord» => exact UndefLaws.«respects_mg_GPCFRecord» hf l
    | «PhysMemRetStatus» => exact UndefLaws.«respects_mg_PhysMemRetStatus» hf l
    | «ExecutionCntxt» => exact UndefLaws.«respects_mg_ExecutionCntxt» hf l
    | «S1TTWParams» => exact UndefLaws.«respects_mg_S1TTWParams» hf l
    | «S2TTWParams» => exact UndefLaws.«respects_mg_S2TTWParams» hf l
    | «TLBContext» => exact UndefLaws.«respects_mg_TLBContext» hf l
    | «TLBIRecord» => exact UndefLaws.«respects_mg_TLBIRecord» hf l
    | «GPTTLBLine» => exact UndefLaws.«respects_mg_GPTTLBLine» hf l
    | «DxB» => exact UndefLaws.«respects_mg_DxB» hf l
    | «AccessDescriptor» => exact UndefLaws.«respects_mg_AccessDescriptor» hf l
    | «CacheRecord» => exact UndefLaws.«respects_mg_CacheRecord» hf l
    | «ExceptionRecord» => exact UndefLaws.«respects_mg_ExceptionRecord» hf l
    | «TTWState» => exact UndefLaws.«respects_mg_TTWState» hf l
    | «TLBIInfo» => exact UndefLaws.«respects_mg_TLBIInfo» hf l
    | «FaultRecord» => exact UndefLaws.«respects_mg_FaultRecord» hf l
    | «TLBRecord» => exact UndefLaws.«respects_mg_TLBRecord» hf l
    | «TranslationStartInfo» => exact UndefLaws.«respects_mg_TranslationStartInfo» hf l
    | «AddressDescriptor» => exact UndefLaws.«respects_mg_AddressDescriptor» hf l
    | «TLBLine» => exact UndefLaws.«respects_mg_TLBLine» hf l
  | _ => simp only [Undef.run]; draw_close hf

theorem prog_respects (p : Prog) (ws : List Loc) (cs : List CallKind) (ks : List RaiseKind)
    (hw : p.Writes ws) (hc : p.Calls cs) (hr : p.Raises ks) (hfo : p.FramesOK)
    (hcf : ∀ k ∈ cs, CallFrames k ws)
    (hcr : ∀ k ∈ cs, ∀ {α : Type} (c : Call α), c.kind = k →
      ∀ (s : St) (e : ArmFull.exception) (s' : St), (c.run : SailM α) s = .error (.User e) s' →
        RaiseKind.of e ∈ ks)
    (hcm : ∀ k ∈ cs, k ∉ memWriteKinds → ∀ {α : Type} (c : Call α), c.kind = k → ∀ s : St,
      (resultState ((c.run : SailM α) s)).mem = s.mem ∧ (resultState ((c.run : SailM α) s)).tags =
          s.tags) :
    Respects p.run ⟨ws, true, ks, cs, true⟩ := by
  -- a call of a listed kind
  have hcall : ∀ {α : Type} (c : Call α), c.kind ∈ cs → Respects c.run ⟨ws, true, ks, cs, true⟩ :=
      by
    intro α c hk s0
    refine ⟨(fun l hl => hcf _ hk c rfl s0 l hl), (fun h => by cases h), (fun e s' he =>
        hcr _ hk c rfl s0 e s' he),
      (fun h => by cases h), (fun hm => ?_)⟩
    have hnm : c.kind ∉ memWriteKinds := fun hmem => hm _ hmem hk
    exact hcm _ hk hnm c rfl s0
  induction p with
  | done => exact respects_pure ()
  | setRegs g fp k ih =>
    cases hw with | setRegs hfp hw' => ?_
    cases hc with | setRegs hc' => ?_
    cases hr with | setRegs hr' => ?_
    cases hfo with | setRegs hfs hfo' => ?_
    refine respects_getBind _ fun s => ?_
    have step : RespectsResult (α := Unit) ⟨ws, true, ks, cs, true⟩ s (.ok ()
        { s with regs := g s s.regs }) := by
      exact rr_okStep (fun l hl => agree_of_frames (hfs s) (fun w hw => hl w (hfp w hw)) s.regs) rfl
          rfl rfl
    exact rr_mono (rr_seq step rfl (ih hw' hc' hr' hfo' _)) (Summary.join_le (Summary.le_refl _)
        (Summary.le_refl _))
  | bump site k ih =>
    cases hw with | bump hw' => ?_
    cases hc with | bump hc' => ?_
    cases hr with | bump hr' => ?_
    cases hfo with | bump hfo' => ?_
    exact respects_bind _ _ (respects_occLabel site) (fun _ => ih hw' hc' hr' hfo')
  | skip sites k ih =>
    cases hw with | skip hw' => ?_
    cases hc with | skip hc' => ?_
    cases hr with | skip hr' => ?_
    cases hfo with | skip hfo' => ?_
    refine respects_getBind _ fun s => ?_
    exact respects_bind _ _ (respects_skipSites _) (fun _ => ih hw' hc' hr' hfo') s
  | peek f k ih =>
    cases hw with | peek hw' => ?_
    cases hc with | peek hc' => ?_
    cases hr with | peek hr' => ?_
    cases hfo with | peek hfo' => ?_
    exact respects_getBind _ fun s => ih _ (hw' _) (hc' _) (hr' _) (hfo' _) s
  | choose site u k ih =>
    cases hw with | choose hw' => ?_
    cases hc with | choose hc' => ?_
    cases hr with | choose hr' => ?_
    cases hfo with | choose hfo' => ?_
    exact respects_bind _ _ (respects_occLabel site)
      (fun l => respects_bind _ _ (respects_undef rfl u l) (fun v =>
                  ih v (hw' v) (hc' v) (hr' v) (hfo' v)))
  | test c t e iht ihe =>
    cases hw with | test hwt hwe => ?_
    cases hc with | test hct hce => ?_
    cases hr with | test hrt hre => ?_
    cases hfo with | test hft hfe => ?_
    refine respects_getBind _ fun s => ?_
    show RespectsResult _ s ((if c s then t.run else e.run) s)
    split
    · exact iht hwt hct hrt hft s
    · exact ihe hwe hce hre hfe s
  | call c k ih =>
    cases hw with | call hw' => ?_
    cases hc with | call hk hc' => ?_
    cases hr with | call hr' => ?_
    cases hfo with | call hfo' => ?_
    refine respects_getBind _ fun s => ?_
    exact respects_bind _ _ (hcall (c s) (hk s)) (fun v => ih v (hw' v) (hc' v) (hr' v) (hfo' v)) s
  | raise e =>
    cases hr with | raise hr' => ?_
    exact respects_getBind _ fun s => rr_throwUser (hr' s)

end Bridge

end IsaWitness.Std.SummaryPhase0
