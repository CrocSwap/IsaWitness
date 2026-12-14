/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionEntryAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionAbortSyndromeAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.RegisterAgreement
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
public import IsaWitness.ModelIface.Step.ExceptionAbortAgreementDefs
import IsaWitness.ModelIface.Step.ExceptionAbortAgreementDefs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionAbortAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions Fault GPCF
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure
    IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.UserView.RegisterAgreement
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

@[expose] public section

private theorem closed : ClosedRL (Agree reads)
    (fun {α : Type} (p : SailM α) => ActionRequires reads p) := actionRequires_closed reads

private theorem syndromeIn {V : List Loc} (mem : ∀ l ∈ reads, l ∈ V) :
    ∀ l ∈ ExceptionAbortSyndromeAgreement.reads, l ∈ V :=
  fun l hl => mem l (List.mem_cons_of_mem _ (List.mem_append_left _ hl))

private theorem routeIn {V : List Loc} (mem : ∀ l ∈ reads, l ∈ V) :
    ∀ l ∈ ExceptionAbortRoutingAgreement.reads, l ∈ V :=
  fun l hl => syndromeIn mem l (List.mem_cons_of_mem _ hl)

private theorem entryIn {V : List Loc} (mem : ∀ l ∈ reads, l ∈ V) :
    ∀ l ∈ ExceptionEntryAgreement.reads, l ∈ V :=
  fun l hl => mem l (List.mem_cons_of_mem _ (List.mem_append_right _ hl))

private theorem pstateIn (l : Loc) (hl : l ∈ Mem.CallFootprintCore.allPStateLocs) :
    l ∈ reads := routeIn (fun _ h => h) l (List.mem_append_right _ hl)

private theorem useSyndrome {α : Type} {p : SailM α}
    (h : ActionRequires ExceptionAbortSyndromeAgreement.reads p) : ActionRequires reads p := by
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact actionRequires_run h (syndromeIn mem)

private theorem useRoute {α : Type} {p : SailM α}
    (h : ActionRequires ExceptionAbortRoutingAgreement.reads p) : ActionRequires reads p := by
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact actionRequires_run h (routeIn mem)

macro "abort_run_read" : tactic => `(tactic| (
  intro a b h
  first
  | exact allPstate_agree h pstateIn
  | exact agree_b64 h .HCR_EL2 (by decide)
  | exact (@congrArg Regs (BitVec 64) ((Loc.field ._PC).copy a b) b Register._PC.get
      (h _ (List.mem_cons_self ..)))))

macro "abort_run" : tactic => `(tactic| repeat'
  first
  | raw_register pstate_subset pstateIn
  | rl_heads closed resolving abort_run_read
  | ev_known_i IsaWitness.Std.UserView.ExceptionAbortAgreement.Leaf
  | rl_prims closed resolving abort_run_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem Leaf.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    ActionRequires reads (IsFeatureImplemented f) :=
  useSyndrome (ExceptionAbortSyndromeAgreement.Leaf.ArmFull.Functions.IsFeatureImplemented f)

theorem Leaf.ArmFull.Functions.EL2Enabled (u : Unit) :
    ActionRequires reads (EL2Enabled u) :=
  useRoute (ExceptionAbortRoutingAgreement.Leaf.ArmFull.Functions.EL2Enabled u)

theorem Leaf.ArmFull.Functions.IsExternalAbort__1 (f : FaultRecord) :
    ActionRequires reads (IsExternalAbort__1 f) :=
  useSyndrome (ExceptionAbortSyndromeAgreement.Leaf.ArmFull.Functions.IsExternalAbort__1 f)

theorem Leaf.ArmFull.Functions.IsSecondStage (f : FaultRecord) :
    ActionRequires reads (IsSecondStage f) :=
  useSyndrome (ExceptionAbortSyndromeAgreement.Leaf.ArmFull.Functions.IsSecondStage f)

theorem Leaf.ArmFull.Functions.AArch64_AbortSyndrome
    (exc : Exception) (fault : FaultRecord) (va : BitVec 64) (el : BitVec 2) :
    ActionRequires reads (AArch64_AbortSyndrome exc fault va el) :=
  useSyndrome (ExceptionAbortSyndromeAgreement.abortSyndrome exc fault va el)

theorem Leaf.ArmFull.Functions.AArch64_SyncExternalAbortTarget (fault : FaultRecord) :
    ActionRequires reads (AArch64_SyncExternalAbortTarget fault) :=
  useRoute (ExceptionAbortRoutingAgreement.syncExternalAbortTarget fault)

theorem Leaf.ArmFull.Functions.AArch64_RouteToSErrorOffset (el : BitVec 2) :
    ActionRequires reads (AArch64_RouteToSErrorOffset el) :=
  useRoute (ExceptionAbortRoutingAgreement.routeToSErrorOffset el)

theorem Leaf.ArmFull.Functions.AArch64_TakeException (el : BitVec 2) (r : ExceptionRecord)
    (pc : BitVec 64) (off : Int) : ActionRequires reads (AArch64_TakeException el r pc off) := by
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact ExceptionEntryAgreement.takeException_agreement (entryIn mem) el r pc off

theorem Leaf.ArmFull.Functions.take_exception (fault : Option FaultRecord) :
    ActionRequires reads (take_exception fault) := by
  change ActionRequires reads (PreSail.logEvent (.takeException fault) : SailM Unit)
  exact closed.logEvent _

theorem instrAddr64 : ActionRequires reads (ThisInstrAddr 64) := by
  unfold ThisInstrAddr
  simp only [beq_self_eq_true, ite_true, pure_bind]
  abort_run

theorem Leaf.ArmFull.Functions.AArch64_DataAbort (va : BitVec 64) (fault : FaultRecord) :
    ActionRequires reads (AArch64_DataAbort va fault) := by
  unfold _root_.ArmFull.Functions.AArch64_DataAbort
  repeat'
    first
    | (ev_head ThisInstrAddr; exact instrAddr64)
    | rl_heads closed resolving abort_run_read
    | ev_known_i IsaWitness.Std.UserView.ExceptionAbortAgreement.Leaf
    | rl_prims closed resolving abort_run_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem Leaf.ArmFull.Functions.AArch64_InstructionAbort (va : BitVec 64) (fault : FaultRecord) :
    ActionRequires reads (AArch64_InstructionAbort va fault) := by
  unfold _root_.ArmFull.Functions.AArch64_InstructionAbort
  repeat'
    first
    | (ev_head ThisInstrAddr; exact instrAddr64)
    | rl_heads closed resolving abort_run_read
    | ev_known_i IsaWitness.Std.UserView.ExceptionAbortAgreement.Leaf
    | rl_prims closed resolving abort_run_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

private theorem assertTrue (msg : String) : ArmFull.assert true msg = pure () := rfl

private theorem ordinaryAbort (va : BitVec 64) (fault : FaultRecord)
    (status : fault.statuscode = Fault_Alignment) (gpc : fault.gpcf.gpf = GPCF_None) :
    ActionRequires reads (AArch64_Abort va fault) := by
  unfold AArch64_Abort IsDebugException
  simp only [status, gpc, show (bne Fault_Alignment Fault_None) = true by decide,
    show (BEq.beq Fault_Alignment Fault_Debug) = false by decide, show (bne GPCF_None GPCF_None) =
        false by decide,
    assertTrue, Bool.false_eq_true, ite_false, pure_bind]
  abort_run

private def ResultSatisfies {α : Type} (P : α → Prop) (p : SailM α) : Prop :=
  ∀ s t r, p s = .ok r t → P r

private theorem resultBind {α β : Type} {P : β → Prop} {p : SailM α} {k : α → SailM β}
    (h : ∀ a, ResultSatisfies P (k a)) : ResultSatisfies P (p >>= k) := by
  intro s t r hr
  cases hp : p s with
  | ok a u => exact h a u t r (by simpa only [Bind.bind, EStateM.bind, hp] using hr)
  | error err u =>
    simp only [Bind.bind, EStateM.bind, hp] at hr
    cases hr

private theorem resultBindKnown {α β : Type} {P : α → Prop} {Q : β → Prop}
    {p : SailM α} {k : α → SailM β} (hp : ResultSatisfies P p)
    (hk : ∀ a, P a → ResultSatisfies Q (k a)) : ResultSatisfies Q (p >>= k) := by
  intro s t r hr
  cases hb : p s with
  | ok a u => exact hk a (hp s u a hb) u t r (by simpa only [Bind.bind, EStateM.bind, hb] using hr)
  | error err u =>
    simp only [Bind.bind, EStateM.bind, hb] at hr
    cases hr

private theorem resultPure {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ResultSatisfies P (pure a) := by
  intro s t r hr
  change EStateM.Result.ok a s = .ok r t at hr
  cases hr
  exact ha

private theorem bindKnown {α β : Type} {V : List Loc} {p : SailM α} {k : α → SailM β}
    {P : α → Prop} (hp : ResultSatisfies P p) (agree : ActionAgreement V SameNonRegs p)
    (next : ∀ a, P a → ActionAgreement V SameNonRegs (k a)) :
    ActionAgreement V SameNonRegs (p >>= k) := by
  intro s t ha hm
  have h := agree s t ha hm
  cases hs : p s with
  | ok a u =>
    cases ht : p t with
    | error err v => simp only [hs, ht, ResRel] at h
    | ok b v =>
      simp only [hs, ht, ResRel] at h
      obtain ⟨rfl, same, related⟩ := h
      simpa only [Bind.bind, EStateM.bind, hs, ht] using next a (hp s u a hs) u v same related
  | error err u =>
    cases ht : p t with
    | ok b v => simp only [hs, ht, ResRel] at h
    | error err' v =>
      simpa only [Bind.bind, EStateM.bind, hs, ht, ResRel] using h

private theorem gpcNone :
    ResultSatisfies (fun g => g.gpf = GPCF_None) (GPCNoFault ()) := by
  unfold GPCNoFault
  refine resultBind (fun _ => ?_)
  exact resultPure rfl

private theorem alignmentShape (acc : AccessDescriptor) :
    ResultSatisfies (fun f => f.statuscode = Fault_Alignment ∧ f.gpcf.gpf = GPCF_None)
      (AlignmentFault acc) := by
  unfold AlignmentFault
  refine resultBind (fun _ => ?_)
  refine resultBindKnown (Q := fun f : FaultRecord =>
    f.statuscode = Fault_Alignment ∧ f.gpcf.gpf = GPCF_None) gpcNone (fun _ hg => ?_)
  exact resultPure ⟨rfl, hg⟩

private theorem alignmentFault (acc : AccessDescriptor) : ActionRequires reads (AlignmentFault acc)
    :=
  by
  unfold AlignmentFault
  abort_run

theorem alignmentAbort (va : BitVec 64) (acc : AccessDescriptor) :
    ActionRequires reads (Exc.run (.alignmentAbort va acc)) := by
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  change ActionAgreement V SameNonRegs (AlignmentFault acc >>= AArch64_Abort va)
  refine bindKnown (alignmentShape acc) (actionRequires_run (alignmentFault acc) mem) ?_
  intro f h
  exact actionRequires_run (ordinaryAbort va f h.1 h.2) mem

theorem Leaf.ArmFull.Functions.ThisInstrAddr (n : Nat) : ActionRequires reads (ThisInstrAddr n) :=
  by
  unfold _root_.ArmFull.Functions.ThisInstrAddr
  abort_run

theorem Leaf.ArmFull.Functions.AArch64_BreakpointException (f : FaultRecord) :
    ActionRequires reads (AArch64_BreakpointException f) := by
  unfold _root_.ArmFull.Functions.AArch64_BreakpointException
  abort_run

theorem Leaf.ArmFull.Functions.AArch64_WatchpointException (va : BitVec 64) (f : FaultRecord) :
    ActionRequires reads (AArch64_WatchpointException va f) := by
  unfold _root_.ArmFull.Functions.AArch64_WatchpointException
  abort_run

theorem Leaf.ArmFull.Functions.AArch64_VectorCatchException (f : FaultRecord) :
    ActionRequires reads (AArch64_VectorCatchException f) := by
  unfold _root_.ArmFull.Functions.AArch64_VectorCatchException
  abort_run

theorem Leaf.ArmFull.Functions.IPAValid (f : FaultRecord) : ActionRequires reads (IPAValid f) :=
  useSyndrome (ExceptionAbortSyndromeAgreement.Leaf.ArmFull.Functions.IPAValid f)

theorem Leaf.ArmFull.Functions.EncodeLDFSC (f : Fault) (level : Int) :
    ActionRequires reads (EncodeLDFSC f level) :=
  useSyndrome (ExceptionAbortSyndromeAgreement.Leaf.ArmFull.Functions.EncodeLDFSC f level)

theorem Leaf.ArmFull.Functions.TakeGPCException (va : BitVec 64) (f : FaultRecord) :
    ActionRequires reads (TakeGPCException va f) := by
  unfold _root_.ArmFull.Functions.TakeGPCException
  abort_run

theorem Leaf.ArmFull.Functions.ReportAsGPCException (f : FaultRecord) :
    ActionRequires reads (ReportAsGPCException f) := by
  unfold _root_.ArmFull.Functions.ReportAsGPCException
  abort_run

theorem abort (va : BitVec 64) (fault : FaultRecord) :
    ActionRequires reads (AArch64_Abort va fault) := by
  unfold AArch64_Abort
  abort_run



end
end IsaWitness.Std.UserView.ExceptionAbortAgreement
