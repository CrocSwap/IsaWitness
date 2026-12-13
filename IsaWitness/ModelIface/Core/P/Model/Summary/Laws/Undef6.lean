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

/-! Draw lemmas for `ModelGen` constructors 713-854 of 854 (one per `ModelGen.run` arm). -/

set_option maxHeartbeats 4000000

theorem UndefLaws.«respects_mg_DCZID_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DCZID_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GMID_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GMID_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HAFGRTR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_HAFGRTR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HDFGRTR2_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_HDFGRTR2_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HDFGRTR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_HDFGRTR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HDFGWTR2_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_HDFGWTR2_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HDFGWTR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_HDFGWTR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HFGRTR2_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_HFGRTR2_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HFGRTR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_HFGRTR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HFGWTR2_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_HFGWTR2_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HFGWTR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_HFGWTR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_CTLR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_CTLR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_IGRPEN1_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_IGRPEN1_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_NMIAR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_NMIAR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_SRE_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_SRE_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_NMIAR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_NMIAR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64ISAR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64ISAR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64ISAR2_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64ISAR2_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64MMFR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64MMFR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64MMFR2_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64MMFR2_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64MMFR3_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64MMFR3_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64MMFR4_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64MMFR4_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64PFR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64PFR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64PFR2_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64PFR2_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64SMFR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64SMFR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64ZFR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64ZFR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_LORC_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_LORC_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_LOREA_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_LOREA_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_LORID_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_LORID_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_LORN_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_LORN_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_LORSA_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_LORSA_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MDSELR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MDSELR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MECIDR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MECIDR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_OSLAR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_OSLAR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMBIDR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMBIDR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMECR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMECR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMMIR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMMIR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSEVFR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMSEVFR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSFCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMSFCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSICR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMSICR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSIRR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMSIRR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSLATFR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMSLATFR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSNEVFR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMSNEVFR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSSCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMSSCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMUACR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMUACR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMXEVCNTR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMXEVCNTR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMZR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMZR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SMIDR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SMIDR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SMPRI_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SMPRI_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPMSELR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPMSELR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PAR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PAR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMDEVARCH_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMDEVARCH_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMEVTYPER0_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMEVTYPER0_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMIIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_AMIIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTFID0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CNTFID0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTIDEVARCH_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTIDEVARCH_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDDEVARCH_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_EDDEVARCH_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICD_TYPER_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICD_TYPER_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64DFR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64DFR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64DFR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64DFR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64ISAR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64ISAR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64MMFR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64MMFR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_AA64PFR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_AA64PFR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCCNTR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMCCNTR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMBPTR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMBPTR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSDSFR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMSDSFR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBSRCINJ_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_BRBSRCINJ_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBTGTINJ_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_BRBTGTINJ_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MAIR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MAIR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MAIR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MAIR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HMAIR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_HMAIR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HMAIR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_HMAIR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DACR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_DACR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGDTR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGDTR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGBCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_DBGBCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGBVR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_DBGBVR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGBXVR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_DBGBXVR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGWCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_DBGWCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGWVR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_DBGWVR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMOVSSET_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMOVSSET_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCCNTR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMCCNTR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_LR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_LR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPMACCESSR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPMACCESSR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_AP1R_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_AP1R_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMEVCNTSVR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMEVCNTSVR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_AP0R_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_AP0R_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_AP1R_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_AP1R_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCCNTSVR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMCCNTSVR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPMACCESSR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPMACCESSR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMICNTSVR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMICNTSVR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMIAR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMIAR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_RNDRRS_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_RNDRRS_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SMPRIMAP_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SMPRIMAP_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_RNDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_RNDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_AP1R_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_AP1R_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPMACCESSR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPMACCESSR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTV_CVAL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTV_CVAL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMEVCNTR1_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMEVCNTR1_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMEVCNTR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMEVCNTR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMEVCNTR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMEVCNTR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMEVCNTR0_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMEVCNTR0_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMEVTYPER1_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMEVTYPER1_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ERXGSR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ERXGSR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBINF_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_BRBINF_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBTGT_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_BRBTGT_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBSRC_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_BRBSRC_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGDTRTXext_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGDTRTXext_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGOSLAR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGOSLAR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGDTRRXext_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGDTRRXext_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_AP1R_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_AP1R_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_AP0R_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_AP0R_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_LR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ICH_LR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMINTENSET_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMINTENSET_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGOSECCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGOSECCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGDTRRXint_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGDTRRXint_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGDTRTXint_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGDTRTXint_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_LRC_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ICH_LRC_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMEVTYPER0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMEVTYPER0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMEVTYPER1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMEVTYPER1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_Explicit_access_kind» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_Explicit_access_kind l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAMinfo» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MPAMinfo l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MemoryAttributes» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MemoryAttributes l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FullAddress» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_FullAddress l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GPCFRecord» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_GPCFRecord l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PhysMemRetStatus» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PhysMemRetStatus l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ExecutionCntxt» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ExecutionCntxt l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_S1TTWParams» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_S1TTWParams l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_S2TTWParams» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_S2TTWParams l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TLBContext» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TLBContext l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TLBIRecord» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TLBIRecord l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GPTTLBLine» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_GPTTLBLine l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DxB» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_DxB l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AccessDescriptor» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AccessDescriptor l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CacheRecord» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CacheRecord l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ExceptionRecord» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ExceptionRecord l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TTWState» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TTWState l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TLBIInfo» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TLBIInfo l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FaultRecord» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_FaultRecord l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TLBRecord» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TLBRecord l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TranslationStartInfo» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TranslationStartInfo l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AddressDescriptor» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AddressDescriptor l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TLBLine» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TLBLine l ()) τ := by
  draw_close hf

end Bridge

end IsaWitness.Std.SummaryPhase0
