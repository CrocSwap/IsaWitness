/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAccessAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionVectorAgreement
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
public import IsaWitness.ModelIface.Step.ExceptionDebugAgreementDefs
import IsaWitness.ModelIface.Step.ExceptionDebugAgreementDefs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionDebugAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure
    IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView (ResRel agree_mono')
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

@[expose] public section

theorem enableAgreementClosed : ClosedRL (Agree enableReads) @EnableAgreement :=
  actionRequires_closed enableReads

theorem useEnableRegimeReads {V : List Loc} (h : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ regimeReads, l ∈ V :=
  fun l m => h l (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m))))

theorem useEnablePStateReads {V : List Loc} (h : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V :=
  fun l m => h l (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ m))))

theorem EnableAuto.ArmFull.Functions.IsInHost (u : Unit) : EnableAgreement (IsInHost u) := by
  cases u
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact isInHost_agreement (useEnableRegimeReads mem)

theorem EnableAuto.ArmFull.Functions.EL2Enabled (u : Unit) : EnableAgreement (EL2Enabled u) := by
  cases u
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact el2Enabled_agreement (useEnableRegimeReads mem)

theorem EnableAuto.ArmFull.Functions.ELUsingAArch32 (el : BitVec 2) : EnableAgreement
    (ELUsingAArch32 el) :=
  by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact elUsingAny_agreement (useEnableRegimeReads mem) el

theorem EnableAuto.ArmFull.Functions.HaveEL (el : BitVec 2) : EnableAgreement (HaveEL el) := by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact haveEl_agreement (useEnableRegimeReads mem) el

macro "enable_read" : tactic => `(tactic| (
  intro a b ha
  first
  | exact allPstate_agree ha (useEnablePStateReads (fun _ h => h))
  | exact agree_b64 ha .HCR_EL2 (by decide)
  | exact agree_b64 ha .SCR_EL3 (by decide)
  | exact agree_b32 ha .SCR (by decide)
  | exact agree_b64 ha .MDCR_EL3 (by decide)
  | exact agree_b64 ha .TCR_EL1 (by decide)
  | exact agree_b64 ha .TCR_EL2 (by decide)
  | exact agree_b64 ha .TCR_EL3 (by decide)
  | exact agree_b64 ha .VBAR_EL1 (by decide)
  | exact agree_b64 ha .VBAR_EL2 (by decide)
  | exact agree_b64 ha .VBAR_EL3 (by decide)
  | exact agree_b64 ha .SPSR_EL1 (by decide)
  | exact agree_b64 ha .SPSR_EL2 (by decide)
  | exact agree_b64 ha .SPSR_EL3 (by decide)
  | exact agree_b64 ha .HPFAR_EL2 (by decide)
  | exact (@congrArg Regs _ ((Loc.field .«__ThisInstrEnc»).copy a b) b
      Register.__ThisInstrEnc.get (ha _ (by decide)))
  | exact agree_b64 ha .MDCCSR_EL0 (by decide)
  | exact agree_b64 ha .DBGPRCR_EL1 (by decide)
  | exact agree_b64 ha .OSDLR_EL1 (by decide)
  | exact agree_b64 ha .OSECCR_EL1 (by decide)
  | exact agree_b64 ha .DLR_EL0 (by decide)
  | exact agree_b64 ha .DSPSR_EL0 (by decide)
  | exact agree_b64 ha .SCTLR_EL1 (by decide)
  | exact agree_b64 ha .SCTLR_EL2 (by decide)
  | exact agree_b64 ha .SCTLR_EL3 (by decide)
  | exact agree_b64 ha .GCSCR_EL1 (by decide)
  | exact agree_b64 ha .GCSCR_EL2 (by decide)
  | exact agree_b64 ha .GCSCR_EL3 (by decide)
  | exact agree_b32 ha ._EDSCR (by decide)
  | exact agree_b32 ha ._DBGPRCR (by decide)
  | exact agree_b32 ha ._DBGOSDLR (by decide)
  | exact agree_b32 ha ._EDECCR (by decide)
  | exact (@congrArg Regs Signal ((Loc.bSignal .DBGEN).copy a b) b Register.DBGEN.get
           (ha _ (by decide)))
  | exact (@congrArg Regs Signal ((Loc.bSignal .SPIDEN).copy a b) b Register.SPIDEN.get
           (ha _ (by decide)))
  | exact (@congrArg Regs Signal ((Loc.bSignal .RTPIDEN).copy a b) b Register.RTPIDEN.get
           (ha _ (by decide)))
  | exact (@congrArg Regs Signal ((Loc.bSignal .RLPIDEN).copy a b) b Register.RLPIDEN.get
           (ha _ (by decide)))
  | exact agree_b32 ha .EDESR (by decide)
  | exact (@congrArg Regs TMState ((Loc.field .TSTATE).copy a b) b Regs.TSTATE (ha _ (by decide)))
  | exact (@congrArg Regs (BitVec 64) ((Loc.field .«_PC»).copy a b) b Register._PC.get
           (ha _ (by decide)))))

macro "enable_step" : tactic => `(tactic| repeat'
  first
  | rl_heads enableAgreementClosed resolving enable_read
  | ev_known_i IsaWitness.Std.UserView.ExceptionDebugAgreement.EnableAuto
  | rl_prims enableAgreementClosed resolving enable_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem EnableAuto.ArmFull.Functions.HaveRME (u : Unit) : EnableAgreement (HaveRME u) := by
  cases u
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_RME

theorem EnableAuto.ArmFull.Functions.HaveSecureEL2Ext (u : Unit) :
    EnableAgreement (HaveSecureEL2Ext u) := by
  cases u
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_SEL2

theorem EnableAuto.ArmFull.Functions.SecureOnlyImplementation (u : Unit) :
    EnableAgreement (SecureOnlyImplementation u) := by
  cases u
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V _ s t ha hm
  change ResRel V SameNonRegs (__IMPDEF_boolean "Secure-only implementation" s)
    (__IMPDEF_boolean "Secure-only implementation" t)
  unfold __IMPDEF_boolean
  rw [secureOnly_run, secureOnly_run]
  exact ⟨rfl, ha, hm⟩

theorem EnableAuto.ArmFull.Functions.HaveSecureState (u : Unit) :
    EnableAgreement (HaveSecureState u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveSecureState
  enable_step

theorem EnableAuto.ArmFull.Functions.EffectiveSCR_EL3_NS (u : Unit) :
    EnableAgreement (EffectiveSCR_EL3_NS u) := by
  cases u
  unfold _root_.ArmFull.Functions.EffectiveSCR_EL3_NS
  enable_step

theorem EnableAuto.ArmFull.Functions.Unreachable (u : Unit) :
    EnableAgreement (Unreachable u) := by
  cases u
  unfold _root_.ArmFull.Functions.Unreachable
  enable_step

theorem EnableAuto.ArmFull.Functions.SecurityStateAtEL (el : BitVec 2) :
    EnableAgreement (SecurityStateAtEL el) := by
  unfold _root_.ArmFull.Functions.SecurityStateAtEL
  enable_step

theorem EnableAuto.ArmFull.Functions.CurrentSecurityState (u : Unit) :
    EnableAgreement (CurrentSecurityState u) := by
  cases u
  unfold _root_.ArmFull.Functions.CurrentSecurityState
  enable_step

theorem EnableAuto.ArmFull.Functions.ConstrainUnpredictableBool (k : Unpredictable) :
    EnableAgreement (ConstrainUnpredictableBool k) := by
  unfold _root_.ArmFull.Functions.ConstrainUnpredictableBool
  enable_step

theorem EnableAuto.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    EnableAgreement (IsFeatureImplemented f) := by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f

theorem EnableAuto.ArmFull.Functions.ELIsInHost (el : BitVec 2) :
    EnableAgreement (ELIsInHost el) := by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact hostMode_agreement (useEnableRegimeReads mem) el

theorem EnableAuto.ArmFull.Functions.HaveAArch32 (u : Unit) : EnableAgreement (HaveAArch32 u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveAArch32
  enable_step

theorem EnableAuto.ArmFull.Functions.HaveAArch64 (u : Unit) : EnableAgreement (HaveAArch64 u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveAArch64
  enable_step

theorem EnableAuto.ArmFull.Functions.UsingAArch32 (u : Unit) : EnableAgreement (UsingAArch32 u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.UsingAArch32
  enable_step

theorem EnableAuto.ArmFull.Functions.S1TranslationRegime (el : BitVec 2) :
    EnableAgreement (S1TranslationRegime el) := by
  unfold _root_.ArmFull.Functions.S1TranslationRegime
  enable_step

theorem EnableAuto.ArmFull.Functions.HavePACExt (u : Unit) : EnableAgreement (HavePACExt u) := by
  cases u
  unfold _root_.ArmFull.Functions.HavePACExt
  enable_step

theorem EnableAuto.ArmFull.Functions.EffectiveTBI (addr : BitVec 64) (instr : Bool) (el : BitVec 2)
    :
    EnableAgreement (EffectiveTBI addr instr el) := by
  unfold _root_.ArmFull.Functions.EffectiveTBI
  enable_step

theorem EnableAuto.ArmFull.Functions.AddrTop (addr : BitVec 64) (instr : Bool) (el : BitVec 2) :
    EnableAgreement (AddrTop addr instr el) := by
  unfold _root_.ArmFull.Functions.AddrTop
  enable_step

theorem EnableAuto.ArmFull.Functions.IsSecureEL2Enabled (u : Unit) :
    EnableAgreement (IsSecureEL2Enabled u) := by
  cases u
  unfold _root_.ArmFull.Functions.IsSecureEL2Enabled
  enable_step


end
end IsaWitness.Std.UserView.ExceptionDebugAgreement
