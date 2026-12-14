/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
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
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionAbortRoutingAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure
    IsaWitness.Std.Kit.Closure.RL
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

@[expose] def reads : List Loc :=
  [.bBitVec_64 .SCTLR2_EL1, .bBitVec_64 .SCTLR2_EL2, .bBitVec_64 .HCRX_EL2,
   .bBitVec_64 .MDCR_EL2, .bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0] ++
  regimeReads ++ Mem.CallFootprintCore.allPStateLocs

private theorem closed : ClosedRL (Agree reads)
    (fun {α : Type} (p : SailM α) => ActionRequires reads p) := actionRequires_closed reads

private theorem useRegime {V : List Loc} (mem : ∀ l ∈ reads, l ∈ V) :
    ∀ l ∈ regimeReads, l ∈ V := by
  intro l hl
  exact mem l (List.mem_append_left _ (List.mem_append_right _ hl))

private theorem usePstate {V : List Loc} (mem : ∀ l ∈ reads, l ∈ V) :
    ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V := by
  intro l hl
  exact mem l (List.mem_append_right _ hl)

macro "abort_route_read" : tactic => `(tactic| (
  intro a b h
  first
  | exact allPstate_agree h (usePstate (fun _ hl => hl))
  | exact agree_b64 h .SCR_EL3 (by decide)
  | exact agree_b64 h .HCR_EL2 (by decide)
  | exact agree_b64 h .HCRX_EL2 (by decide)
  | exact agree_b64 h .SCTLR2_EL1 (by decide)
  | exact agree_b64 h .SCTLR2_EL2 (by decide)
  | exact agree_b64 h .MDCR_EL2 (by decide)
  | exact agree_b32 h ._EDSCR (by decide)
  | exact agree_b64 h .MDCCSR_EL0 (by decide)
  | exact agree_b32 h .SCR (by decide)))

macro "abort_route" : tactic => `(tactic| repeat'
  first
  | rl_heads closed resolving abort_route_read
  | ev_known_i IsaWitness.Std.UserView.ExceptionAbortRoutingAgreement.Leaf
  | rl_prims closed resolving abort_route_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem Leaf.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    ActionRequires reads (IsFeatureImplemented f) := by
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f

theorem Leaf.ArmFull.Functions.HaveEL (el : BitVec 2) : ActionRequires reads (HaveEL el) := by
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact haveEl_agreement (useRegime mem) el

theorem Leaf.ArmFull.Functions.EL2Enabled (u : Unit) : ActionRequires reads (EL2Enabled u) := by
  cases u
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact el2Enabled_agreement (useRegime mem)

theorem Leaf.ArmFull.Functions.ELUsingAArch32 (el : BitVec 2) :
    ActionRequires reads (ELUsingAArch32 el) := by
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact elUsingAny_agreement (useRegime mem) el

theorem Leaf.ArmFull.Functions.IsInHost (u : Unit) : ActionRequires reads (IsInHost u) := by
  cases u
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact isInHost_agreement (useRegime mem)

theorem Leaf.ArmFull.Functions.EDSCR_read (u : Unit) : ActionRequires reads (EDSCR_read u) := by
  cases u
  unfold _root_.ArmFull.Functions.EDSCR_read
  abort_route

theorem Leaf.ArmFull.Functions.Halted (u : Unit) : ActionRequires reads (Halted u) := by
  cases u
  unfold _root_.ArmFull.Functions.Halted
  abort_route

theorem Leaf.ArmFull.Functions.EffectiveEA (u : Unit) : ActionRequires reads (EffectiveEA u) := by
  cases u
  unfold _root_.ArmFull.Functions.EffectiveEA
  abort_route

theorem Leaf.ArmFull.Functions.IsHCRXEL2Enabled (u : Unit) :
    ActionRequires reads (IsHCRXEL2Enabled u) := by
  cases u
  unfold _root_.ArmFull.Functions.IsHCRXEL2Enabled
  abort_route

theorem Leaf.ArmFull.Functions.IsSCTLR2EL2Enabled (u : Unit) :
    ActionRequires reads (IsSCTLR2EL2Enabled u) := by
  cases u
  unfold _root_.ArmFull.Functions.IsSCTLR2EL2Enabled
  abort_route

theorem Leaf.ArmFull.Functions.IsSCTLR2EL1Enabled (u : Unit) :
    ActionRequires reads (IsSCTLR2EL1Enabled u) := by
  cases u
  unfold _root_.ArmFull.Functions.IsSCTLR2EL1Enabled
  abort_route

theorem Leaf.ArmFull.Functions.SCR_GEN_read (u : Unit) : ActionRequires reads (SCR_GEN_read u) := by
  cases u
  unfold _root_.ArmFull.Functions.SCR_GEN_read
  abort_route

theorem Leaf.ArmFull.Functions.ExtAbortToA64 (fault : FaultRecord) :
    ActionRequires reads (ExtAbortToA64 fault) := by
  unfold _root_.ArmFull.Functions.ExtAbortToA64
  abort_route

theorem peErrorState (fault : FaultRecord) : ActionRequires reads (AArch64_PEErrorState fault) := by
  unfold AArch64_PEErrorState
  abort_route

theorem routeToSErrorOffset (el : BitVec 2) : ActionRequires reads (AArch64_RouteToSErrorOffset el)
    :=
  by
  unfold AArch64_RouteToSErrorOffset
  abort_route

theorem syncExternalAbortTarget (fault : FaultRecord) :
    ActionRequires reads (AArch64_SyncExternalAbortTarget fault) := by
  unfold AArch64_SyncExternalAbortTarget
  abort_route


end
end IsaWitness.Std.UserView.ExceptionAbortRoutingAgreement
