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

/-! Draw lemmas for `ModelGen` constructors 143-285 of 854 (one per `ModelGen.run` arm). -/

set_option maxHeartbeats 4000000

theorem UndefLaws.«respects_mg_DSPSR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DSPSR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DSPSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_DSPSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DSPSR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_DSPSR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_TCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_TCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TCR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_TCR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBIDR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_BRBIDR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSIDR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMSIDR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMSCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMSCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMBLIMITR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMBLIMITR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMBSR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMBSR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ZCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ZCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ZCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ZCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ZCR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ZCR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SMCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SMCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SMCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SMCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SMCR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SMCR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GCSPR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GCSPR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GCSPR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GCSPR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GCSPR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GCSPR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GCSPR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GCSPR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CPACR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CPACR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CPTR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CPTR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CPTR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CPTR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CPACR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_CPACR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HCPTR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_HCPTR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_NSACR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_NSACR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGOSDLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGOSDLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_OSDLR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_OSDLR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGPRCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGPRCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGPRCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_DBGPRCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GCSCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GCSCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GCSCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GCSCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GCSCR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GCSCR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MDSCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MDSCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_OSLSR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_OSLSR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGOSLSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGOSLSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_HCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HSCTLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_HSCTLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SCTLR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SCTLR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SCTLR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SCTLR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SCTLR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SCTLR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SCTLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_SCTLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ESR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ESR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ESR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ESR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ESR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ESR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HPFAR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_HPFAR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MFAR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MFAR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PFAR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PFAR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PFAR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PFAR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPSR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPSR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPSR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPSR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPSR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPSR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPSR_abt_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPSR_abt_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPSR_fiq_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPSR_fiq_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPSR_hyp_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPSR_hyp_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPSR_irq_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPSR_irq_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPSR_mon_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPSR_mon_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPSR_svc_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPSR_svc_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SPSR_und_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SPSR_und_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDECCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_EDECCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_OSECCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_OSECCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_EDESR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_EDESR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GCSCRE0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GCSCRE0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HCRX_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_HCRX_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAM2_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAM2_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAM3_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAM3_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAM1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAM1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAMIDR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAMIDR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAMHCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAMHCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAMVPM0_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAMVPM0_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAMVPMV_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAMVPMV_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAMVPM1_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAMVPM1_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAMVPM2_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAMVPM2_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAMVPM3_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAMVPM3_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAMVPM4_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAMVPM4_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAMVPM5_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAMVPM5_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAMVPM6_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAMVPM6_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAMVPM7_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAMVPM7_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAM0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAM0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPAMSM_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPAMSM_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CLIDR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CLIDR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CONTEXTIDR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CONTEXTIDR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TTBCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TTBCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CONTEXTIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CONTEXTIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TTBR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TTBR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TTBR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TTBR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HTTBR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_HTTBR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TTBR0_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TTBR0_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TTBR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TTBR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TTBR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TTBR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TTBR1_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TTBR1_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HPFAR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_HPFAR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_HSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MVBAR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MVBAR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DFSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_DFSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_IFSR32_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_IFSR32_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_IFSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_IFSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGDSCRext_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGDSCRext_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGDSCRint_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGDSCRint_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_HCR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_HCR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SCTLR2_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SCTLR2_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_SCTLR2_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_SCTLR2_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FPEXC32_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_FPEXC32_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FPEXC_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_FPEXC_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHP_CTL_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHP_CTL_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHP_CTL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHP_CTL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHP_CVAL_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHP_CVAL_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHP_CVAL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHP_CVAL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTP_CTL_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTP_CTL_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTP_CTL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTP_CTL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTP_CVAL_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTP_CVAL_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTP_CVAL_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTP_CVAL_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTV_CTL_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTV_CTL_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTV_CVAL_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTV_CVAL_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHPS_CTL_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHPS_CTL_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHPS_CVAL_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHPS_CVAL_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHVS_CTL_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHVS_CTL_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHVS_CVAL_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHVS_CVAL_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHV_CTL_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHV_CTL_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHV_CVAL_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHV_CVAL_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTPS_CTL_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTPS_CTL_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTPS_CVAL_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTPS_CVAL_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_CNTCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTSCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_CNTSCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTKCTL_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTKCTL_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GPCCR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GPCCR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GPTBR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GPTBR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_GICC_CTLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_GICC_CTLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MAIR2_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MAIR2_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MAIR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MAIR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PIRE0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PIRE0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PIR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PIR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TCR2_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TCR2_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MAIR2_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MAIR2_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MAIR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MAIR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PIR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PIR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TCR2_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TCR2_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PIRE0_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PIRE0_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MAIR2_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MAIR2_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MAIR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MAIR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PIR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PIR_EL3_Type l ()) τ := by
  draw_close hf

end Bridge

end IsaWitness.Std.SummaryPhase0
