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

/-! Draw lemmas for `ModelGen` constructors 428-569 of 854 (one per `ModelGen.run` arm). -/

set_option maxHeartbeats 4000000

theorem UndefLaws.«respects_mg_GICR_INVLPIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_INVLPIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_ISENABLER0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_ISENABLER0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_MPAMIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_MPAMIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_PARTIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_PARTIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_PENDBASER_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_PENDBASER_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_PROPBASER_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_PROPBASER_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_SETLPIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_SETLPIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_STATUSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_STATUSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_SYNCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_SYNCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_VPENDBASER_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_VPENDBASER_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_VPROPBASER_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_VPROPBASER_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_VSGIPENDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_VSGIPENDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_VSGIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_VSGIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_WAKER_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_WAKER_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICV_ABPR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICV_ABPR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICV_AEOIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICV_AEOIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICV_AHPPIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICV_AHPPIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICV_AIAR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICV_AIAR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICV_BPR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICV_BPR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICV_CTLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICV_CTLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICV_DIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICV_DIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICV_EOIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICV_EOIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICV_HPPIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICV_HPPIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICV_IAR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICV_IAR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICV_PMR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICV_PMR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICV_RPR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICV_RPR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICV_STATUSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICV_STATUSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GITS_CBASER_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GITS_CBASER_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GITS_CREADR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GITS_CREADR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GITS_CTLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GITS_CTLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GITS_CWRITER_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GITS_CWRITER_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GITS_IIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GITS_IIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GITS_MPAMIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GITS_MPAMIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GITS_MPIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GITS_MPIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GITS_PARTIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GITS_PARTIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GITS_SGIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GITS_SGIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GITS_STATUSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GITS_STATUSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GITS_TYPER_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GITS_TYPER_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_MCTLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_MCTLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_MGRPEN1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_MGRPEN1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_MSRE_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_MSRE_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMAUTHSTATUS_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMAUTHSTATUS_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCFGR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMCFGR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCGCR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMCGCR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCIDR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMCIDR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCIDR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMCIDR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCIDR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMCIDR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCIDR3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMCIDR3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMDEVID_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMDEVID_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMDEVTYPE_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMDEVTYPE_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMIIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMIIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMITCTRL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMITCTRL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMLAR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_PMLAR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMLSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_PMLSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMMIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_PMMIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMPCSCTL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMPCSCTL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMPCSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMPCSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMPIDR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMPIDR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMPIDR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMPIDR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMPIDR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMPIDR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMPIDR3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMPIDR3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMPIDR4_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMPIDR4_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMVCIDSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMVCIDSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMVIDSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMVIDSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCFGR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMCFGR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCFGR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_AMCFGR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCGCR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMCGCR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCGCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_AMCGCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCNTENCLR0_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMCNTENCLR0_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCNTENCLR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMCNTENCLR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCNTENCLR1_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMCNTENCLR1_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCNTENCLR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMCNTENCLR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCNTENSET0_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMCNTENSET0_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCNTENSET0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMCNTENSET0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCNTENSET1_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMCNTENSET1_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCNTENSET1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMCNTENSET1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMCR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_AMCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMUSERENR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMUSERENR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMUSERENR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMUSERENR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CCSIDR2_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CCSIDR2_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CCSIDR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CCSIDR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CCSIDR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CCSIDR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CCSIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CCSIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHCTL_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CNTHCTL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHPS_CTL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHPS_CTL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHVS_CTL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHVS_CTL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHV_CTL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHV_CTL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTV_CTL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTV_CTL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CSSELR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CSSELR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CSSELR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CSSELR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_CTR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGAUTHSTATUS_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGAUTHSTATUS_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGAUTHSTATUS_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGAUTHSTATUS_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGCLAIMCLR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGCLAIMCLR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGCLAIMCLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGCLAIMCLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGCLAIMSET_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGCLAIMSET_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGCLAIMSET_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGCLAIMSET_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MDCCINT_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MDCCINT_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGDCCINT_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGDCCINT_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MDRAR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MDRAR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGDRAR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_DBGDRAR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGVCR32_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGVCR32_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGVCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_DBGVCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ERRIDR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ERRIDR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ERRIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ERRIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ERRSELR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ERRSELR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ERRSELR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ERRSELR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_RMR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_RMR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HRMR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_HRMR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HSTR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_HSTR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HSTR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_HSTR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HTCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_HTCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TRFCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TRFCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HTRFCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_HTRFCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_ASGI1R_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_ASGI1R_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_ASGI1R_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_ASGI1R_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_BPR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_BPR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_BPR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_BPR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_BPR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_BPR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_BPR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_BPR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_CTLR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_CTLR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_CTLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_CTLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_DIR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_DIR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_DIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ICC_DIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_EOIR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_EOIR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_EOIR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_EOIR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_EOIR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_EOIR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_EOIR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_EOIR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_HPPIR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_HPPIR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_HPPIR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_HPPIR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_HPPIR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_HPPIR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_HPPIR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_HPPIR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_SRE_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_SRE_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_HSRE_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_HSRE_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_IAR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_IAR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_IAR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_IAR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_IAR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_IAR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_IAR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_IAR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_IGRPEN0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_IGRPEN0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_IGRPEN0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_IGRPEN0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_IGRPEN1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_IGRPEN1_EL1_Type l ()) τ := by
  draw_close hf

end Bridge

end IsaWitness.Std.SummaryPhase0
