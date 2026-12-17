/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.SpeQueryAgreement

/-! `ActionRequires pollPubReads` for the interrupt-poll callees that steer a choice draw
(`HaveFeatNMI`, `SCTLR_read__1`, `IsHCRXEL2Enabled`; G4 TPI). `pollPubReads` is `speReads` plus the
SCTLR, HCRX and `_HCR` controls: no PSTATE beyond EL/nRW, no `_EDSCR`, `MDCCSR_EL0` or
`__GIC_Pending`. The `SpeQuery` leaves are reused by weakening. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.Std.UserView.PollPub

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

open Regime SimdAccess

@[expose] public section

/-- The poll's control reads that may steer a choice draw. -/
def pollPubReads : List Loc :=
  SpeQuery.speReads ++
    [.bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2, .bBitVec_64 .SCTLR_EL3,
     .bBitVec_64 .HCRX_EL2, .bBitVec_32 ._HCR]

def PollActionAgreement {α : Type} (p : SailM α) : Prop := ActionRequires pollPubReads p

theorem pollClosed : ClosedRL (Agree pollPubReads) @PollActionAgreement :=
  actionRequires_closed pollPubReads

theorem of_spe {α : Type} {p : SailM α} (h : SpeQuery.SpeActionAgreement p) :
    PollActionAgreement p := by
  show ActionRequires pollPubReads p
  have h' : ActionRequires SpeQuery.speReads p := h
  unfold ActionRequires at h' ⊢
  exact fun V hV => h' V (fun l hl => hV l (List.mem_append_left _ hl))

private theorem pstateEL_bind {α : Type}
    (f : BitVec 2 → SailM α)
    (finish : ∀ el, ActionRequires pollPubReads (f el)) :
    ActionRequires pollPubReads (do let p ← readReg Register.PSTATE; f p.EL) := by
  unfold ActionRequires
  intro V mem
  exact readEl_agreement (mem _ (by decide)) f (fun el => actionRequires_run (finish el) mem)

macro "poll_query_read" : tactic => `(tactic| (
  intro a b ha
  first
  | exact agree_b64 ha .HCR_EL2 (by decide)
  | exact agree_b64 ha .SCR_EL3 (by decide)
  | exact agree_b32 ha .SCR (by decide)
  | exact agree_b64 ha .SCTLR_EL1 (by decide)
  | exact agree_b64 ha .SCTLR_EL2 (by decide)
  | exact agree_b64 ha .SCTLR_EL3 (by decide)
  | exact agree_b64 ha .HCRX_EL2 (by decide)
  | exact agree_b32 ha ._HCR (by decide)))

macro "poll_query_step" : tactic => `(tactic| repeat'
  first
  | rl_heads pollClosed resolving poll_query_read
  | ev_known_i IsaWitness.Std.UserView.PollPub.PollAuto
  | exact of_spe (SpeQuery.SpeAuto.ArmFull.Functions.EL2Enabled _)
  | exact of_spe (SpeQuery.SpeAuto.ArmFull.Functions.HaveEL _)
  | exact of_spe (SpeQuery.SpeAuto.ArmFull.Functions.IsInHost _)
  | exact of_spe (SpeQuery.SpeAuto.ArmFull.Functions.ELIsInHost _)
  | exact of_spe (SpeQuery.SpeAuto.ArmFull.Functions.ELUsingAArch32 _)
  | exact of_spe (SpeQuery.SpeAuto.ArmFull.Functions.HaveVirtHostExt _)
  | exact of_spe (SpeQuery.SpeAuto.ArmFull.Functions.IsFeatureImplemented _)
  | exact of_spe (SpeQuery.SpeAuto.ArmFull.Functions.HaveAArch32 _)
  | exact of_spe (SpeQuery.SpeAuto.ArmFull.Functions.HaveAArch64 _)
  | exact of_spe (SpeQuery.SpeAuto.ArmFull.Functions.UsingAArch32 _)
  | rl_prims pollClosed resolving poll_query_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem PollAuto.ArmFull.Functions.HaveFeatNMI (u : Unit) :
    PollActionAgreement (HaveFeatNMI u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveFeatNMI
  poll_query_step

theorem PollAuto.ArmFull.Functions.S1TranslationRegime (el : BitVec 2) :
    PollActionAgreement (S1TranslationRegime el) := by
  unfold _root_.ArmFull.Functions.S1TranslationRegime
  poll_query_step

theorem PollAuto.ArmFull.Functions.S1TranslationRegime__1 (u : Unit) :
    PollActionAgreement (S1TranslationRegime__1 u) := by
  cases u
  unfold _root_.ArmFull.Functions.S1TranslationRegime__1
  exact pstateEL_bind _ (fun el => PollAuto.ArmFull.Functions.S1TranslationRegime el)

theorem PollAuto.ArmFull.Functions.SCTLR_read (regime : BitVec 2) :
    PollActionAgreement (SCTLR_read regime) := by
  unfold _root_.ArmFull.Functions.SCTLR_read
  poll_query_step

theorem PollAuto.ArmFull.Functions.SCTLR_read__1 (u : Unit) :
    PollActionAgreement (SCTLR_read__1 u) := by
  cases u
  unfold _root_.ArmFull.Functions.SCTLR_read__1
  poll_query_step

theorem PollAuto.ArmFull.Functions.IsHCRXEL2Enabled (u : Unit) :
    PollActionAgreement (IsHCRXEL2Enabled u) := by
  cases u
  unfold _root_.ArmFull.Functions.IsHCRXEL2Enabled
  poll_query_step

end
end IsaWitness.Std.UserView.PollPub
