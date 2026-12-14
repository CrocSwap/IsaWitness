/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Agreement.Internal.SequentialAgreement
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
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionAbortRoutingAgreement
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionAbortSyndromeAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure
    IsaWitness.Std.Kit.Closure.RL
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

@[expose] def reads : List Loc := .bBool .C40_IMPDEF_BOOL_0 :: ExceptionAbortRoutingAgreement.reads

private theorem closed : ClosedRL (Agree reads)
    (fun {α : Type} (p : SailM α) => ActionRequires reads p) := actionRequires_closed reads

private theorem routeIn {V : List Loc} (mem : ∀ l ∈ reads, l ∈ V) :
    ∀ l ∈ ExceptionAbortRoutingAgreement.reads, l ∈ V :=
  fun l hl => mem l (List.mem_cons_of_mem _ hl)

private theorem useRoute {α : Type} {p : SailM α}
    (h : ActionRequires ExceptionAbortRoutingAgreement.reads p) : ActionRequires reads p := by
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact actionRequires_run h (routeIn mem)

private theorem pstateIn (l : Loc) (hl : l ∈ Mem.CallFootprintCore.allPStateLocs) :
    l ∈ reads := List.mem_cons_of_mem _ (List.mem_append_right _ hl)

macro "abort_read" : tactic => `(tactic| (
  intro a b h
  first
  | exact agree_bBool h .C40_IMPDEF_BOOL_0 (by decide)
  | exact allPstate_agree h pstateIn
  | exact agree_b64 h .HCR_EL2 (by decide)))

macro "abort_leaf" : tactic => `(tactic| repeat'
  first
  | rl_heads closed resolving abort_read
  | ev_known_i IsaWitness.Std.UserView.ExceptionAbortSyndromeAgreement.Leaf
  | rl_prims closed resolving abort_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem Leaf.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    ActionRequires reads (IsFeatureImplemented f) := by
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f

theorem Leaf.ArmFull.Functions.EL2Enabled (u : Unit) : ActionRequires reads (EL2Enabled u) :=
  useRoute (ExceptionAbortRoutingAgreement.Leaf.ArmFull.Functions.EL2Enabled u)

theorem Leaf.ArmFull.Functions.AArch64_PEErrorState (fault : FaultRecord) :
    ActionRequires reads (AArch64_PEErrorState fault) :=
      useRoute (ExceptionAbortRoutingAgreement.peErrorState fault)

theorem Leaf.ArmFull.Functions.ExceptionSyndrome (exc : Exception) :
    ActionRequires reads (ExceptionSyndrome exc) := by
  unfold _root_.ArmFull.Functions.ExceptionSyndrome
  abort_leaf

theorem Leaf.ArmFull.Functions.IsSecondStage (fault : FaultRecord) :
    ActionRequires reads (IsSecondStage fault) := by
  unfold _root_.ArmFull.Functions.IsSecondStage
  abort_leaf

theorem Leaf.ArmFull.Functions.IsExternalAbort__1 (fault : FaultRecord) :
    ActionRequires reads (IsExternalAbort__1 fault) := by
  unfold _root_.ArmFull.Functions.IsExternalAbort__1 IsExternalAbort
  abort_leaf

theorem Leaf.ArmFull.Functions.IsExternalSyncAbort__1 (fault : FaultRecord) :
    ActionRequires reads (IsExternalSyncAbort__1 fault) := by
  unfold _root_.ArmFull.Functions.IsExternalSyncAbort__1 IsExternalSyncAbort
  abort_leaf

theorem Leaf.ArmFull.Functions.IPAValid (fault : FaultRecord) :
    ActionRequires reads (IPAValid fault) := by
  unfold _root_.ArmFull.Functions.IPAValid
  abort_leaf

theorem Leaf.ArmFull.Functions.LS64InstructionSyndrome (u : Unit) :
    ActionRequires reads (LS64InstructionSyndrome u) := by
  cases u
  unfold _root_.ArmFull.Functions.LS64InstructionSyndrome
  abort_leaf

theorem Leaf.ArmFull.Functions.AArch64_EncodeSyncErrorSyndrome (state : ErrorState) :
    ActionRequires reads (AArch64_EncodeSyncErrorSyndrome state) := by
  cases state <;> unfold _root_.ArmFull.Functions.AArch64_EncodeSyncErrorSyndrome <;> abort_leaf

theorem Leaf.ArmFull.Functions.EncodeLDFSC (fault : Fault) (level : Int) :
    ActionRequires reads (EncodeLDFSC fault level) := by
  unfold _root_.ArmFull.Functions.EncodeLDFSC
  abort_leaf

private theorem tableWalkISV :
    __IMPDEF_boolean "ISV on second stage translation table walk" =
        (readReg Register.C40_IMPDEF_BOOL_0 : SailM Bool) :=
      by
  funext s
  unfold __IMPDEF_boolean ImpDefBool
  simp (config := {decide := true}) only [↓reduceIte]

theorem Leaf.ArmFull.Functions.AArch64_FaultSyndrome
    (d_side : Bool) (fault : FaultRecord) (pavalid : Bool) :
    ActionRequires reads (AArch64_FaultSyndrome d_side fault pavalid) := by
  unfold _root_.ArmFull.Functions.AArch64_FaultSyndrome
  simp only [tableWalkISV]
  abort_leaf

private theorem pfarValid : __IMPDEF_boolean "PFAR_ELx is valid" = (pure true : SailM Bool) := by
  funext s
  unfold __IMPDEF_boolean ImpDefBool
  simp (config := {decide := true}) only [↓reduceIte]

theorem abortSyndrome (exc : Exception) (fault : FaultRecord) (va : BitVec 64) (el : BitVec 2) :
    ActionRequires reads (AArch64_AbortSyndrome exc fault va el) := by
  unfold AArch64_AbortSyndrome
  simp only [pfarValid]
  abort_leaf


end
end IsaWitness.Std.UserView.ExceptionAbortSyndromeAgreement
