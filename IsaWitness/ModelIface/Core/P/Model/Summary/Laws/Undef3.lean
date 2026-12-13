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

/-! Draw lemmas for `ModelGen` constructors 286-427 of 854 (one per `ModelGen.run` arm). -/

set_option maxHeartbeats 4000000

theorem UndefLaws.«respects_mg_SCTLR2_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SCTLR2_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TTBR0_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TTBR0_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTKCTL_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CNTKCTL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_GCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_RGSR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_RGSR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TFSRE0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TFSRE0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TFSR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TFSR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TFSR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TFSR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TFSR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TFSR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CONTEXTIDR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CONTEXTIDR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGBCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGBCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGBVR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGBVR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDSCR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDSCR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VTCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_VTCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VTTBR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_VTTBR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VTTBR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_VTTBR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGWCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGWCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGWVR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGWVR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_POR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_POR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_POR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_POR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_POR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_POR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_POR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_POR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MECID_P0_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MECID_P0_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VMECID_P_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_VMECID_P_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MECID_A0_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MECID_A0_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MECID_A1_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MECID_A1_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MECID_P1_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MECID_P1_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MECID_RL_A_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MECID_RL_A_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_S2PIR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_S2PIR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VSTCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_VSTCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VSTTBR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_VSTTBR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_S2POR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_S2POR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VMECID_A_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_VMECID_A_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_RCWMASK_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_RCWMASK_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_RCWSMASK_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_RCWSMASK_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VNCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_VNCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HFGITR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_HFGITR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DISR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DISR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DISR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_DISR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VDFSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_VDFSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VSESR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_VSESR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VDISR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_VDISR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VDISR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_VDISR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_RVBAR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_RVBAR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_RVBAR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_RVBAR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_RVBAR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_RVBAR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCIDR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_AMCIDR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCIDR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_AMCIDR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCIDR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_AMCIDR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCIDR3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_AMCIDR3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMDEVTYPE_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMDEVTYPE_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMPIDR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_AMPIDR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMPIDR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_AMPIDR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMPIDR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_AMPIDR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMPIDR3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_AMPIDR3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMPIDR4_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_AMPIDR4_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTEL0ACR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTEL0ACR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTID_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_CNTID_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTNSAR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CNTNSAR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_CNTSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTIAUTHSTATUS_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTIAUTHSTATUS_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTICIDR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTICIDR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTICIDR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTICIDR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTICIDR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTICIDR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTICIDR3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTICIDR3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTICONTROL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTICONTROL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTIDEVCTL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTIDEVCTL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTIDEVID_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTIDEVID_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTIDEVTYPE_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTIDEVTYPE_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTIITCTRL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTIITCTRL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTILAR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CTILAR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTILSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CTILSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTIPIDR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTIPIDR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTIPIDR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTIPIDR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTIPIDR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTIPIDR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTIPIDR3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTIPIDR3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CTIPIDR4_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CTIPIDR4_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGDEVID1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGDEVID1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGDIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_DBGDIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDAA32PFR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_EDAA32PFR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDCIDR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDCIDR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDCIDR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDCIDR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDCIDR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDCIDR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDCIDR3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDCIDR3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDDEVID_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDDEVID_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDDEVID1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_EDDEVID1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDDEVTYPE_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_EDDEVTYPE_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDDFR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_EDDFR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDDFR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDDFR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDHSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_EDHSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDITCTRL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_EDITCTRL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDLAR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_EDLAR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDLSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_EDLSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDPCSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDPCSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDPFR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_EDPFR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDPIDR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDPIDR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDPIDR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDPIDR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDPIDR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDPIDR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDPIDR3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDPIDR3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDPIDR4_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDPIDR4_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDPRCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDPRCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDPRSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDPRSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDRCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_EDRCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDVIDSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDVIDSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICC_ABPR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICC_ABPR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICC_AEOIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICC_AEOIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICC_AHPPIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICC_AHPPIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICC_AIAR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICC_AIAR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICC_BPR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICC_BPR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICC_DIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICC_DIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICC_EOIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICC_EOIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICC_HPPIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICC_HPPIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICC_IAR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICC_IAR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICC_PMR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICC_PMR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICC_RPR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICC_RPR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICC_STATUSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICC_STATUSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICD_CLRSPI_NSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICD_CLRSPI_NSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICD_CLRSPI_SR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICD_CLRSPI_SR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICD_CTLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICD_CTLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICD_IIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICD_IIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICD_SETSPI_NSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICD_SETSPI_NSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICD_SETSPI_SR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICD_SETSPI_SR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICD_SGIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICD_SGIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICD_STATUSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICD_STATUSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICD_TYPER2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICD_TYPER2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICH_EISR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICH_EISR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICH_ELRSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICH_ELRSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICH_HCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICH_HCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICH_MISR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICH_MISR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICH_VMCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICH_VMCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICH_VTR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICH_VTR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICM_CLRSPI_NSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICM_CLRSPI_NSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICM_CLRSPI_SR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICM_CLRSPI_SR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICM_IIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICM_IIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICM_SETSPI_NSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICM_SETSPI_NSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICM_SETSPI_SR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICM_SETSPI_SR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICM_TYPER_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICM_TYPER_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_CLRLPIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_CLRLPIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_CTLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_CTLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_IIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_IIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_INMIR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_INMIR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICR_INVALLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICR_INVALLR_Type l ()) τ := by
  draw_close hf

end Bridge

end IsaWitness.Std.SummaryPhase0
