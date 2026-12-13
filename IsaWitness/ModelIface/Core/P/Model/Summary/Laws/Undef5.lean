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

/-! Draw lemmas for `ModelGen` constructors 570-712 of 854 (one per `ModelGen.run` arm). -/

set_option maxHeartbeats 4000000

theorem UndefLaws.«respects_mg_ICC_IGRPEN1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_IGRPEN1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_PMR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ICC_PMR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_RPR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_RPR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_RPR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ICC_RPR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_SGI0R_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_SGI0R_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_SGI0R_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_SGI0R_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_SGI1R_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_SGI1R_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_SGI1R_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_SGI1R_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_SRE_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICC_SRE_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICC_SRE_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ICC_SRE_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_EISR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_EISR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_EISR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_EISR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_ELRSR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_ELRSR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_ELRSR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_ELRSR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_HCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_HCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_HCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ICH_HCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_MISR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_MISR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_MISR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_MISR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_VMCR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_VMCR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_VMCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_VMCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_VTR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICH_VTR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICH_VTR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ICH_VTR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_BPR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_BPR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_BPR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_BPR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_BPR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_BPR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_BPR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_BPR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_CTLR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_CTLR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_CTLR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_CTLR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_DIR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_DIR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_DIR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ICV_DIR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_EOIR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_EOIR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_EOIR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_EOIR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_EOIR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_EOIR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_EOIR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_EOIR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_HPPIR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_HPPIR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_HPPIR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_HPPIR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_HPPIR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_HPPIR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_HPPIR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_HPPIR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_IAR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_IAR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_IAR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_IAR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_IAR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_IAR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_IAR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_IAR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_IGRPEN0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_IGRPEN0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_IGRPEN0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_IGRPEN0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_IGRPEN1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_IGRPEN1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_IGRPEN1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_IGRPEN1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_PMR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_PMR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_PMR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ICV_PMR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_RPR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ICV_RPR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ICV_RPR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ICV_RPR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_DFR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_DFR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_DFR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ID_DFR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR5_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR5_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR5_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR5_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_MMFR5_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_MMFR5_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_MMFR5_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_MMFR5_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_PFR2_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_PFR2_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_PFR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ID_PFR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ISR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ISR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ISR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_ISR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPIDR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MPIDR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MPIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MPIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MVFR2_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MVFR2_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MVFR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MVFR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PAR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_PAR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCNTEN_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMCNTEN_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMINTENSET_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMINTENSET_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMINTEN_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMINTEN_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMOVS_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_PMOVS_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSELR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMSELR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSELR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMSELR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSWINC_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMSWINC_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMSWINC_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMSWINC_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMUSERENR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMUSERENR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMUSERENR_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMUSERENR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PRRR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_PRRR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_RMR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_RMR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_RMR_EL3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_RMR_EL3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_RMR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_RMR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TRFCR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_TRFCR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TRFCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TRFCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TTBCR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_TTBCR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VMPIDR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_VMPIDR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VMPIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_VMPIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VPIDR_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_VPIDR_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VPIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_VPIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_VTCR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_VTCR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DBGDEVID_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DBGDEVID_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_FPSID_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_FPSID_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_DFR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_DFR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_TLBTR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_TLBTR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CLIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_CLIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_DFR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ID_DFR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR2_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR2_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR3_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR3_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR4_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR4_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR4_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR4_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR6_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR6_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_ISAR6_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_ISAR6_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_MMFR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_MMFR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_MMFR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_MMFR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_MMFR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_MMFR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_MMFR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_MMFR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_MMFR2_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_MMFR2_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_MMFR2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_MMFR2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_MMFR3_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_MMFR3_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_MMFR3_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_MMFR3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_MMFR4_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_MMFR4_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_MMFR4_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_MMFR4_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_PFR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_PFR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_PFR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ID_PFR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_PFR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ID_PFR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ID_PFR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_ID_PFR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MIDR_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MIDR_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MIDR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MIDR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MVFR0_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MVFR0_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MVFR0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MVFR0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MVFR1_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_MVFR1_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_MVFR1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_MVFR1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_NMRR_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel) :
    Respects (undefined_NMRR_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCEID0_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMCEID0_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCEID0_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMCEID0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCEID1_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_PMCEID1_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCEID1_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMCEID1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCEID2_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMCEID2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_PMCEID3_Type» {τ : Summary} (hf : τ.mayFail = true) (l : ChoiceLabel)
    :
    Respects (undefined_PMCEID3_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_ACCDATA_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_ACCDATA_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_AMCG1IDR_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_AMCG1IDR_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_BRBINFINJ_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_BRBINFINJ_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHPS_TVAL_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHPS_TVAL_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHP_TVAL_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHP_TVAL_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHVS_TVAL_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHVS_TVAL_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTHV_TVAL_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTHV_TVAL_EL2_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTPS_TVAL_EL1_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTPS_TVAL_EL1_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTP_TVAL_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTP_TVAL_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_CNTV_TVAL_EL0_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_CNTV_TVAL_EL0_Type l ()) τ := by
  draw_close hf

theorem UndefLaws.«respects_mg_DACR32_EL2_Type» {τ : Summary} (hf : τ.mayFail = true) (l :
    ChoiceLabel) :
    Respects (undefined_DACR32_EL2_Type l ()) τ := by
  draw_close hf

end Bridge

end IsaWitness.Std.SummaryPhase0
