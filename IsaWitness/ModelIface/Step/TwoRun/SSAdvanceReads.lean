/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionAdapterAgreement

/-!
# `ModelIface.Step.TwoRun.SSAdvanceReads`: `SSAdvance` reads only `ssReads` (C6 2a.4b)

`ssAdvance_requires : ActionRequires ssReads (SSAdvance ())`, with `ssReads` = `regimeReads`
plus `PSTATE.SS`, `MDCR_EL2`, `MDSCR_EL1`, `_HDCR` and `_HCR`. Unlike
`ExceptionAdapterAgreement.EnableAuto.ArmFull.Functions.SSAdvance` (over `enableReads`, every
PSTATE field), `ssReads` leaves out `NZCV` and the other PSTATE fields. The two whole-PSTATE
reads are projected: `CurrentSecurityState` uses only `PSTATE.EL` (`readEL_requires`), and
`SSAdvance` itself tests `PSTATE.SS` (`readSS_requires`) and clears it (`clearSS_requires`: each
run keeps its own other fields). The rest is the `ExceptionAdapterAgreement` automation, rebuilt
over `ssReads` (`SSAuto`).
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView (ResRel)
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- The registers `SSAdvance` reads (no `NZCV`; of PSTATE only `EL`, `nRW`, `SS`). -/
@[expose] def ssReads : List Loc :=
  regimeReads ++ [.pstate .SS, .bBitVec_64 .MDCR_EL2, .bBitVec_64 .MDSCR_EL1,
    .bBitVec_32 ._HDCR, .bBitVec_32 ._HCR]

theorem ssClosed : ClosedRL (Agree ssReads)
    (fun {α : Type} (p : SailM α) => ActionRequires ssReads p) :=
  actionRequires_closed ssReads

private theorem useRegime {V : List Loc} (h : ∀ l ∈ ssReads, l ∈ V) :
    ∀ l ∈ regimeReads, l ∈ V :=
  fun l m => h l (List.mem_append_left _ m)

local macro "ss_read" : tactic => `(tactic| (
  intro a b ha
  first
  | exact agree_b64 ha .HCR_EL2 (by decide)
  | exact agree_b64 ha .SCR_EL3 (by decide)
  | exact agree_b32 ha .SCR (by decide)
  | exact agree_b64 ha .MDCR_EL2 (by decide)
  | exact agree_b64 ha .MDSCR_EL1 (by decide)
  | exact agree_b32 ha ._HDCR (by decide)
  | exact agree_b32 ha ._HCR (by decide)
  | exact (@congrArg Regs _ ((Loc.field .FeatureImpl).copy a b) b
      Register.FeatureImpl.get (ha _ (by decide)))))

local macro "ss_step" : tactic => `(tactic| repeat'
  first
  | rl_heads ssClosed resolving ss_read
  | ev_known_i IsaWitness.ModelIface.Step.TwoRun.SSAuto
  | rl_prims ssClosed resolving ss_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem SSAuto.ArmFull.Functions.IsInHost (u : Unit) : ActionRequires ssReads (IsInHost u) := by
  cases u
  unfold ActionRequires
  intro V mem
  exact isInHost_agreement (useRegime mem)

theorem SSAuto.ArmFull.Functions.EL2Enabled (u : Unit) :
    ActionRequires ssReads (EL2Enabled u) := by
  cases u
  unfold ActionRequires
  intro V mem
  exact el2Enabled_agreement (useRegime mem)

theorem SSAuto.ArmFull.Functions.ELUsingAArch32 (el : BitVec 2) :
    ActionRequires ssReads (ELUsingAArch32 el) := by
  unfold ActionRequires
  intro V mem
  exact elUsingAny_agreement (useRegime mem) el

theorem SSAuto.ArmFull.Functions.HaveEL (el : BitVec 2) : ActionRequires ssReads (HaveEL el) := by
  unfold ActionRequires
  intro V mem
  exact haveEl_agreement (useRegime mem) el

theorem SSAuto.ArmFull.Functions.ELIsInHost (el : BitVec 2) :
    ActionRequires ssReads (ELIsInHost el) := by
  unfold ActionRequires
  intro V mem
  exact hostMode_agreement (useRegime mem) el

theorem SSAuto.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    ActionRequires ssReads (IsFeatureImplemented f) := by
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f

theorem SSAuto.ArmFull.Functions.HaveRME (u : Unit) : ActionRequires ssReads (HaveRME u) := by
  cases u
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_RME

theorem SSAuto.ArmFull.Functions.HaveSecureEL2Ext (u : Unit) :
    ActionRequires ssReads (HaveSecureEL2Ext u) := by
  cases u
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_SEL2

theorem SSAuto.ArmFull.Functions.SecureOnlyImplementation (u : Unit) :
    ActionRequires ssReads (SecureOnlyImplementation u) := by
  cases u
  unfold ActionRequires
  intro V _ s t ha hm
  change ResRel V SameNonRegs (__IMPDEF_boolean "Secure-only implementation" s)
    (__IMPDEF_boolean "Secure-only implementation" t)
  unfold __IMPDEF_boolean
  rw [secureOnly_run, secureOnly_run]
  exact ⟨rfl, ha, hm⟩

theorem SSAuto.ArmFull.Functions.HaveSecureState (u : Unit) :
    ActionRequires ssReads (HaveSecureState u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveSecureState
  ss_step

theorem SSAuto.ArmFull.Functions.EffectiveSCR_EL3_NS (u : Unit) :
    ActionRequires ssReads (EffectiveSCR_EL3_NS u) := by
  cases u
  unfold _root_.ArmFull.Functions.EffectiveSCR_EL3_NS
  ss_step

theorem SSAuto.ArmFull.Functions.Unreachable (u : Unit) :
    ActionRequires ssReads (Unreachable u) := by
  cases u
  unfold _root_.ArmFull.Functions.Unreachable
  ss_step

theorem SSAuto.ArmFull.Functions.SecurityStateAtEL (el : BitVec 2) :
    ActionRequires ssReads (SecurityStateAtEL el) := by
  unfold _root_.ArmFull.Functions.SecurityStateAtEL
  ss_step

theorem SSAuto.ArmFull.Functions.HaveAArch32 (u : Unit) :
    ActionRequires ssReads (HaveAArch32 u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveAArch32
  ss_step

theorem SSAuto.ArmFull.Functions.HaveAArch64 (u : Unit) :
    ActionRequires ssReads (HaveAArch64 u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveAArch64
  ss_step

theorem SSAuto.ArmFull.Functions.DebugTargetFrom (s : SecurityState) :
    ActionRequires ssReads (DebugTargetFrom s) := by
  unfold _root_.ArmFull.Functions.DebugTargetFrom
  ss_step

private theorem pstate_field {V : List Loc} {a b : Regs} (ha : Agree V a b) (f : PField)
    (hf : Loc.pstate f ∈ V) : (Loc.pstate f).copy a b = b := ha _ hf

/-- Reading PSTATE and keeping only `EL`. -/
theorem readEL_requires :
    ActionRequires ssReads
      (do let p ← readReg Register.PSTATE; pure p.EL : SailM (BitVec 2)) := by
  unfold ActionRequires
  intro V mem s t ha hm
  have h := congrArg (fun r : Regs => r.PSTATE.EL)
    (pstate_field ha .EL (mem _ (by decide)))
  exact ⟨h, ha, hm⟩

/-- Reading PSTATE and testing only `SS`. -/
theorem readSS_requires :
    ActionRequires ssReads
      (do let p ← readReg Register.PSTATE; pure (p.SS == 1#1) : SailM Bool) := by
  unfold ActionRequires
  intro V mem s t ha hm
  have h := congrArg (fun r : Regs => r.PSTATE.SS)
    (pstate_field ha .SS (mem _ (by decide)))
  exact ⟨congrArg (· == 1#1) h, ha, hm⟩

/-- Clearing `PSTATE.SS`: each run keeps its own other PSTATE fields. -/
theorem clearSS_requires :
    ActionRequires ssReads
      (do let p ← readReg Register.PSTATE; writeReg Register.PSTATE { p with SS := 0#1 } :
        SailM Unit) := by
  unfold ActionRequires
  intro V _ s t ha hm
  refine ⟨rfl, ?_, ?_⟩
  · intro l hl
    have c := congrArg (fun r : Regs => { r with PSTATE := { r.PSTATE with SS := 0#1 } })
      (ha l hl)
    cases l <;> try (first | exact c | rfl)
    case pstate f => cases f <;> first | exact c | rfl
    case field f => cases f <;> exact c
  · exact IsaWitness.Std.UserView.sameNonRegs_regs _ _ _ _ hm

theorem SSAuto.ArmFull.Functions.CurrentSecurityState (u : Unit) :
    ActionRequires ssReads (CurrentSecurityState u) := by
  cases u
  have e : (_root_.ArmFull.Functions.CurrentSecurityState () : SailM SecurityState) =
      ((do let p ← readReg Register.PSTATE; pure p.EL : SailM (BitVec 2)) >>=
        _root_.ArmFull.Functions.SecurityStateAtEL) := by
    unfold _root_.ArmFull.Functions.CurrentSecurityState
    simp only [bind_assoc, pure_bind]
  rw [e]
  exact ssClosed.bind _ _ readEL_requires SSAuto.ArmFull.Functions.SecurityStateAtEL

theorem SSAuto.ArmFull.Functions.DebugTarget (u : Unit) :
    ActionRequires ssReads (DebugTarget u) := by
  cases u
  unfold _root_.ArmFull.Functions.DebugTarget
  exact ssClosed.bind _ _ (SSAuto.ArmFull.Functions.CurrentSecurityState ())
    SSAuto.ArmFull.Functions.DebugTargetFrom

/-- `SSAdvance` reads only `ssReads`. -/
theorem ssAdvance_requires : ActionRequires ssReads (SSAdvance ()) := by
  unfold _root_.ArmFull.Functions.SSAdvance
  repeat'
    first
    | exact readSS_requires
    | exact clearSS_requires
    | rl_heads ssClosed resolving ss_read
    | ev_known_i IsaWitness.ModelIface.Step.TwoRun.SSAuto
    | rl_prims ssClosed resolving ss_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

end IsaWitness.ModelIface.Step.TwoRun
