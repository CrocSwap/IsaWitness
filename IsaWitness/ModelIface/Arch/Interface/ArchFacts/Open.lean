/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.EntryFps
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Arch.Interface.Exception.SveRestore
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.PropsUpd
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Post5Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Spsr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Svc
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.UndefEntry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Vo
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.EntryAbortRoute.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryInterruptLevel
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Stmts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadChunk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadSingleRaw
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StorePair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Loop.StageLoopBodies
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.SysTableRows.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.S1
@[expose] public section

/-!
# IsaWitness.ModelIface.Arch.Interface.ArchFacts.Open

[F], D830: the OPEN Arch obligations. For each interface Facts class some of whose facts are proved
in modules not landed yet (IgpCongr, Kept.S01P05, DcZva, WpEL x4, Pair, LS64, lo32 cones), the
missing facts restated verbatim as their own class `Open.<class>.Facts`; `Export.ArchFacts` takes
these as instance arguments. Generated by genopen.py. -/

namespace IsaWitness.Std.Debug.Off
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS IsaWitness.Std.Kit.StepRuntime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Debug.Internal.Off.Pmu` facts whose proofs are in modules not yet
    landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.Pmu.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  cycleAmbient_pairwise :
      CycleAmbient.Pairwise (fun l l' => UserView.LocAlg.overlap l l' = false)
  pmu_quiet : ∀ (s : State) (h : Off s) (hu : UserCtx s) (ev : BitVec 16),
      Quiet (PMUEvent ev) s ()
end IsaWitness.Std.Debug.Off

namespace IsaWitness.Std.Debug.Off
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Debug.Internal.Off.SpePost` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePost.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  speHooks_off :
      SpeHooksOffStmt
  spePost_idle_run : ∀ (s : State) (idle : Register.SPESampleInFlight.get s.regs = false),
      SPEPostExecution () s = .ok () s
end IsaWitness.Std.Debug.Off

namespace IsaWitness.Std.Debug.Off
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Debug.Internal.Off.SpePre` facts whose proofs are in modules not yet
    landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePre.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  spePre_quiet : ∀ (s : State) (h : Off s),
      Quiet (SPEPreExecution ()) s ()
end IsaWitness.Std.Debug.Off

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.AbortEntryLevel` facts whose proofs are in modules not yet
    landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.AbortEntryLevel.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  abort_elevated : ∀ (va : BitVec 64) (fault : FaultRecord),
      ElevatedUser (AArch64_Abort va fault)
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std.Exception
open ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.BranchTargetEntry` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.BranchTargetEntry.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  branchTargetException_handoff : ∀ (va : BitVec 52) (s : State) (el0 : s.regs.PSTATE.EL = EL0)
      (no32 : featureAt s.regs .FEAT_AA32EL3 = false),
      Lead (AArch64_BranchTargetException va) s (fun next => ∃ record : ExceptionRecord,
        record.exceptype = .Exception_BranchTarget ∧
        next = AArch64_TakeException (undefTarget (el2Enabled s).1
          ((Register.HCR_EL2.get s.regs).getLsbD 27)) record s.regs._PC 0)
  branchTargetException_handoff_with_record : ∀ (va : BitVec 52) (s : State) (el0 :
      s.regs.PSTATE.EL = EL0) (no32 : featureAt s.regs .FEAT_AA32EL3 = false),
      Lead (AArch64_BranchTargetException va) s (fun next => ∃ record : ExceptionRecord,
        record.exceptype = .Exception_BranchTarget ∧ record.ipavalid = false ∧ record.pavalid =
            false ∧
        next = AArch64_TakeException (undefTarget (el2Enabled s).1
          ((Register.HCR_EL2.get s.regs).getLsbD 27)) record s.regs._PC 0)
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std.Exception
open ArmFull.Functions
open IsaWitness.Std.Exception.Drive
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.EntryAbortRoute` facts whose proofs are in modules not yet
    landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.EntryAbortRoute.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  instructionAbortRoute_agrees :
      instructionAbortRoute AArch64_TakeException = AArch64_InstructionAbort
  instructionAbortRoute_lead : ∀ (next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit)
      (va : BitVec 64) (fault : FaultRecord) (s : State) (el2 s2 rme df : Bool) (hgpf :
      fault.gpcf.gpf = .GPCF_None) (hel : s.regs.PSTATE.EL = 0#2 ∨ s.regs.PSTATE.EL = 1#2) (hAE :
      fault.statuscode ≠ .Fault_AsyncExternal) (hEA : RQ s (IsExternalAbort__1 fault) false) (hDF :
      RQ s (HaveDoubleFaultExt ()) df) (hRME : RQ s (HaveRME ()) rme) (hE2 : RQ s (EL2Enabled ())
      el2) (hS2 : RQ s (IsSecondStage fault) s2) (hAS : ∀ t, Same s t → ∃ rec, Keeps
      (AArch64_AbortSyndrome .Exception_InstructionAbort fault va (abortTarget el2
      ((Register.HCR_EL2.get s.regs).getLsbD 27) s2)) t rec),
      Lead (instructionAbortRoute next va fault) s (fun Y => ∃ (rec : ExceptionRecord) (u : State),
        Same s u ∧ Keeps (AArch64_AbortSyndrome .Exception_InstructionAbort fault va
          (abortTarget el2 ((Register.HCR_EL2.get s.regs).getLsbD 27) s2)) u rec ∧
        Y = (take_exception (some fault) >>= fun _ =>
          next (abortTarget el2 ((Register.HCR_EL2.get s.regs).getLsbD 27) s2) rec s.regs._PC 0))
  instructionAbortSyndrome_fields : ∀ (va : BitVec 64) (fault : FaultRecord) (target : BitVec 2) (s
      t : State) (rec : ExceptionRecord) (shape : TranslationFaultShape fault) (noPfar : featureAt
      s.regs .FEAT_PFAR = false) (hr : AArch64_AbortSyndrome .Exception_InstructionAbort fault va
      target s = .ok rec t),
      rec.exceptype = .Exception_InstructionAbort ∧ rec.pavalid = false
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime IsaWitness.Std.Exception.Drive
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime IsaWitness.Std.Exception.Drive
open IsaWitness.Std.Regime
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.Internal.AbortHandoff` facts whose proofs are in modules
    not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part0
    [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  keeps_absyn : ∀ (exc : Exception) (fault : FaultRecord) (va : BitVec 64) (tel : BitVec 2) (t :
      State) (hu : Debug.UserCtx t) (hf : TranslationFaultShape fault),
      ∃ rec, Keeps (AArch64_AbortSyndrome exc fault va tel) t rec
  keeps_of_run : ∀ {α : Type} {x : SailM α} {s : State} {v : α} (h : x s = .ok v s),
      Keeps x s v
  rq_dfault : ∀ (r : State),
      RQ r (HaveDoubleFaultExt ()) (featureAt r.regs .FEAT_DoubleFault)
  rq_el2Enabled : ∀ (r : State) (h3 : featureAt r.regs .FEAT_AA32EL3 = false),
      RQ r (EL2Enabled ()) (IsaWitness.Std.Regime.el2Enabled r).1
  rq_feature : ∀ (r : State) (f : Feature),
      RQ r (IsFeatureImplemented f) (featureAt r.regs f)
  rq_isDebugException : ∀ (r : State) (fault : FaultRecord) (hf : TranslationFaultShape fault),
      RQ r (IsDebugException fault) false
  rq_isExternalAbort : ∀ (r : State) (fault : FaultRecord) (hf : TranslationFaultShape fault),
      RQ r (IsExternalAbort__1 fault) false
  rq_isSecondStage : ∀ (r : State) (fault : FaultRecord) (hf : TranslationFaultShape fault),
      RQ r (IsSecondStage fault) false
  rq_rme : ∀ (r : State),
      RQ r (HaveRME ()) (featureAt r.regs .FEAT_RME)
  userCtx_congr : ∀ {s t : State} (h : Debug.UserCtx s) (e : t.regs = s.regs),
      Debug.UserCtx t
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime IsaWitness.Std.Exception.Drive
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime IsaWitness.Std.Exception.Drive
open IsaWitness.Std.Regime
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.Internal.AbortHandoff` facts whose proofs are in modules
    not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part1
    [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  el2Enabled_congr : ∀ (s t : State) (h : t.regs = s.regs) (h3 : featureAt s.regs .FEAT_AA32EL3 =
      false),
      (el2Enabled t).1 = (el2Enabled s).1
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std.Exception
open ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime IsaWitness.Std.Exception.Drive
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.Internal.AbortTarget` facts whose proofs are in modules
    not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortTarget.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  abortTarget_el2 : ∀ (el2En tge s2 : Bool) (h : abortTarget el2En tge s2 = 2#2),
      el2En = true
  abort_handoff_target : ∀ (va : BitVec 64) (fault : FaultRecord) (s : State) (hu : Debug.UserCtx
      s) (hf : TranslationFaultShape fault) (hnv2 : featureAt s.regs .FEAT_NV2 = false),
      Lead (AArch64_Abort va fault) s (fun Y => ∃ rec : ExceptionRecord,
        Y = (take_exception (some fault) >>= fun _ =>
          AArch64_TakeException (abortTarget (IsaWitness.Std.Regime.el2Enabled s).1
            ((Register.HCR_EL2.get s.regs).getLsbD 27) false) rec s.regs._PC 0))
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std.Exception
open ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception.Drive
open IsaWitness.Std.Kit.StepRuntime
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.Internal.DataAbortRecord` facts whose proofs are in
    modules not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.DataAbortRecord.Facts
    [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  dataAbort_handoff_with_record : ∀ (va : BitVec 64) (fault : FaultRecord) (s : State) (user :
      Debug.UserCtx s) (shape : TranslationFaultShape fault) (data : (fault.access.acctype ==
      .AccessType_IFETCH) = false) (noNv2 : featureAt s.regs .FEAT_NV2 = false) (noPfar : featureAt
      s.regs .FEAT_PFAR = false),
      Lead (AArch64_Abort va fault) s (fun action => ∃ record : ExceptionRecord,
        record.exceptype = .Exception_DataAbort ∧ record.pavalid = false ∧
        action = (take_exception (some fault) >>= fun _ =>
          AArch64_TakeException (abortTarget (el2Enabled s).1
            ((Register.HCR_EL2.get s.regs).getLsbD 27) false) record s.regs._PC 0))
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.SimdAccess IsaWitness.Std.Kit.StepRuntime
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.Internal.EntryCatchRuns` facts whose proofs are in modules
    not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryCatchRuns.Facts
    [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  haltingAllowed_ok : ∀ (s : State) (noRme : featureAt s.regs .FEAT_RME = false) (no32 :
      noAArch32Above s.regs) (enabled : s.regs.PSTATE.EL = EL2 → (el2Enabled s).1 = true),
      ∃ b t, HaltingAllowed () s = .ok b t
  securityAtEL_noRme_ok : ∀ (el : BitVec 2) (s : State) (noRME : featureAt s.regs .FEAT_RME =
      false) (no32 : noAArch32Above s.regs) (enabled : el = EL2 → (el2Enabled s).1 = true),
      ∃ v t, SecurityStateAtEL el s = .ok v t
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception.Iesb
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.LocAlg
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.Internal.EntryIesbObserved` facts whose proofs are in
    modules not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryIesbObserved.Facts
    [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  takeException_observed :
      TakeExceptionObserved entrySub
end IsaWitness.Std.Exception.Iesb

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.Internal.EntryInterruptLevel` facts whose proofs are in
    modules not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts
    [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  elevated_bind : ∀ {α : Type} {head : SailM α} {tail : α → SailM Unit} (first : GoodPrefix head)
      (next : ∀ value, ElevatedUser (tail value)),
      ElevatedUser (head >>= tail)
  elevated_ite : ∀ (condition : Prop) [Decidable condition] (yes no : SailM Unit) (left :
      ElevatedUser yes) (right : ElevatedUser no),
      ElevatedUser (if condition then yes else no)
  elevated_terminal : ∀ (target : BitVec 2) (record : ExceptionRecord) (returnPC : BitVec 64)
      (vector : Int),
      ElevatedUser (AArch64_TakeException target record returnPC vector)
  ordinaryInterrupt_elevated : ∀ {s t : State} {e : exception} {kind : Exception} {virtual esb :
      Bool} (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
      (width : s.regs.PSTATE.nRW = 0#1) (running : haltedB s.regs = false) (quiet : CatchQuiet s)
      (noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0) (actual :
      ordinaryInterruptCaller kind virtual esb s = .error (.User e) t),
      t.regs.PSTATE.EL ≠ EL0
  pollRoute_aarch32 : ∀ (el : BitVec 2),
      GoodPrefix (ELUsingAArch32 el)
  pollRoute_addr :
      GoodPrefix (ThisInstrAddr 64)
  pollRoute_assert : ∀ (truth : Bool) (location : String),
      GoodPrefix (ArmFull.assert truth location)
  pollRoute_el2Enabled :
      GoodPrefix (EL2Enabled ())
  pollRoute_occ : ∀ (site : Nat),
      GoodPrefix (PreSail.occLabel site : SailM ChoiceLabel)
  pollRoute_syndrome : ∀ (e : Exception),
      GoodPrefix (ExceptionSyndrome e)
  prefix_bind : ∀ {α β : Type} {head : SailM α} {tail : α → SailM β} (first : GoodPrefix head)
      (next : ∀ value, GoodPrefix (tail value)),
      GoodPrefix (head >>= tail)
  prefix_ite : ∀ {α : Type} (condition : Prop) [Decidable condition] (yes no : SailM α) (left :
      GoodPrefix yes) (right : GoodPrefix no),
      GoodPrefix (if condition then yes else no)
  prefix_ok : ∀ {α : Type} (action : SailM α) (ran : ∀ s, ∃ value t, action s = .ok value t ∧
      entryLevelControls t = entryLevelControls s),
      GoodPrefix action
  prefix_pure : ∀ {α : Type} (value : α),
      GoodPrefix (pure value : SailM α)
  prefix_read : ∀ {α : Type} (reg : RegisterRef Regs α),
      GoodPrefix (readReg reg : SailM α)
  ready_same : ∀ {s t : State} (same : entryLevelControls t = entryLevelControls s),
      ReadyAt s → ReadyAt t
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.Internal.EntryInterruptRoutes` facts whose proofs are in
    modules not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptRoutes.Facts
    [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  EntryLivenessConfig_congr : ∀ {a b : Regs} (features : b.FeatureImpl = a.FeatureImpl) (sve :
      Register.__max_implemented_sveveclen.get b = Register.__max_implemented_sveveclen.get a) (sme
      : Register.__max_implemented_smeveclen.get b = Register.__max_implemented_smeveclen.get a)
      (cfg : EntryLivenessConfig a),
      EntryLivenessConfig b
  ordinaryInterruptCaller_fiq : ∀ (virtual esb : Bool),
      ordinaryInterruptCaller .Exception_FIQ virtual esb =
        (if virtual then AArch64_TakeVirtualFIQException () else AArch64_TakePhysicalFIQException
            ())
  ordinaryInterruptCaller_irq : ∀ (virtual esb : Bool),
      ordinaryInterruptCaller .Exception_IRQ virtual esb =
        (if virtual then AArch64_TakeVirtualIRQException () else AArch64_TakePhysicalIRQException
            ())
  ordinaryInterruptCaller_serror : ∀ (virtual esb : Bool),
      ordinaryInterruptCaller .Exception_SError virtual esb =
        (if virtual then AArch64_TakeVirtualSErrorException () else
            AArch64_TakePhysicalSErrorException esb)
  ordinaryInterrupt_taken : ∀ (kind : Exception) (virtual esb : Bool) (supported : kind =
      .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError) (s entry : State) (el :
      BitVec 2) (record : ExceptionRecord) (ret : BitVec 64) (off : Int) (cfg : EntryLivenessConfig
      s.regs) (el0 : s.regs.PSTATE.EL = EL0) (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec
      64 → Int → SailM Unit, ordinaryInterruptRoute kind virtual esb next s = next el record ret
      off entry) (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry),
      ∃ t, ordinaryInterruptCaller kind virtual esb s = .error (.User (.Error_ExceptionTaken ())) t
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.SimdAccess IsaWitness.Std.Mem
open IsaWitness.Std.Kit.StepRuntime
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.Internal.EntryLiveness` facts whose proofs are in modules
    not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryLiveness.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  EntryLivenessConfig_intro : ∀ {r : Regs} (aa64 : featureAt r .FEAT_AA64EL0 = true) (noAa32El0 :
      featureAt r .FEAT_AA32EL0 = false) (noAa32Above : noAArch32Above r) (noSme : featureAt r
      .FEAT_SME = false) (noRme : featureAt r .FEAT_RME = false) (noPfar : featureAt r .FEAT_PFAR =
      false) (noBrbe : featureAt r .FEAT_BRBE = false) (noGcs : featureAt r .FEAT_GCS = false)
      (vectorLengths : ImplementationParametersWellFormed r),
      EntryLivenessConfig r
  EntryLivenessRecord_intro : ∀ {r : Regs} {rec : ExceptionRecord} (kind : EntryLivenessKind
      rec.exceptype) (instrLength : EntryReportReadsLength rec.exceptype → r.«__ThisInstrEnc» ≠
      .__T16) (noPa : rec.pavalid = false),
      EntryLivenessRecord r rec
  entryLivenessKind_iff : ∀ (kind : Exception),
      EntryLivenessKind kind ↔
        ((kind = .Exception_SupervisorCall ∨ kind = .Exception_Uncategorized ∨
          kind = .Exception_InstructionAbort ∨ kind = .Exception_SError ∨
          kind = .Exception_BranchTarget ∨ kind = .Exception_DataAbort ∨ kind =
              .Exception_SPAlignment ∨
          kind = .Exception_AdvSIMDFPAccessTrap ∨ kind = .Exception_FPTrappedException ∨
          kind = .Exception_SoftwareBreakpoint ∨ kind = .Exception_PACFail ∨
          kind = .Exception_PACTrap ∨ kind = .Exception_SystemRegisterTrap ∨ kind =
              .Exception_WFxTrap) ∨
          kind = .Exception_IRQ ∨ kind = .Exception_FIQ)
  takeException_el0_taken : ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
      (s : State) (ctx : Iesb.EntryCtx el s) (quiet : CatchQuiet s) (el0 : s.regs.PSTATE.EL = EL0)
      (cfg : EntryLivenessConfig s.regs) (record : EntryLivenessRecord s.regs rec),
      ∃ t, AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Regime
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.Internal.EntryReportRuns` facts whose proofs are in
    modules not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryReportRuns.Facts
    [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  entryReportReadsLength_iff : ∀ (kind : Exception),
      EntryReportReadsLength kind ↔
        (kind = .Exception_SupervisorCall ∨ kind = .Exception_BranchTarget ∨ kind =
            .Exception_DataAbort ∨
        kind = .Exception_AdvSIMDFPAccessTrap ∨ kind = .Exception_FPTrappedException ∨
        kind = .Exception_SoftwareBreakpoint ∨ kind = .Exception_PACFail ∨
        kind = .Exception_PACTrap ∨ kind = .Exception_SystemRegisterTrap ∨ kind =
            .Exception_WFxTrap)
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception.IntHookEl0
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.LdstKit
open IsaWitness.Std.Exception.Drive
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.Internal.IntHookEl0` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.IntHookEl0.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  interruptHook_el0 : ∀ (req : InterruptReq) (s : State) (hu : Debug.UserCtx s) (htme : featureAt
      s.regs .FEAT_TME = false),
      ∃ (Y : SailM Bool) (s' : State), Same s s' ∧ TakePendingInterrupts req s = Y s' ∧
        (Y = pure false ∨ ∃ E ∈ interruptEntries req.iesb_req, Y = (do E; pure true))
  keeps_of_rframe : ∀ {α : Type} {m : SailM α} {s : State} (h : RegsFrameOk m s) (t : State) (e :
      Same s t),
      ∃ v, Keeps m t v
  pendPhys_rframe : ∀ (s0 : State) (el0 : s0.regs.PSTATE.EL = 0#2) (h32 : noAArch32Above s0.regs)
      (h64 : featureAt s0.regs .FEAT_AA64EL0 = true) (mask : BitVec 3),
      RegsFrameOk (AArch64_PendingUnmaskedPhysicalInterrupts mask) s0
end IsaWitness.Std.Exception.IntHookEl0

namespace IsaWitness.Std.Exception
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Exception.Internal.TranslateFault` facts whose proofs are in modules
    not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.TranslateFault.Facts
    [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  translateAddress_with_fault_shape : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c :
      Cfg} (scope : InScope s va acc c) (aligned : Bool) (size : Int),
      Runs (AArch64_TranslateAddress va acc aligned size) s (fun ad u =>
        let result := translate c (memOf s) (accessOf acc aligned) va
        ∃ alt ∈ result.alts, ∃ events,
          Agrees s va acc c alt.outcome ad ∧
          FrameUpd c.ee (leafBase acc result s) u events alt.update ∧
          memAccesses events = accessesOf result alt.update ∧
          (IsFault ad = true → TranslationFaultShape ad.fault ∧ ad.fault.access = acc))
end IsaWitness.Std.Exception

namespace IsaWitness.Std.UserView
open ArmFull ArmFull.Functions Sail
open Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Fetch.FetchControl` facts whose proofs are in modules not yet
    landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchControl.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  checkSoftwareStep_off : ∀ (s : State) (hel : s.regs.PSTATE.EL = EL0) (ha : noAArch32Above s.regs)
      (hv : SecurityEncodingValid s.regs) (ns : security0 s.regs = .SS_NonSecure) (off :
      _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1),
      Runs (CheckSoftwareStep ()) s (fun _ t =>
        Frame { s with regs := Register.__InstructionStep.set false s.regs } t)
  generateNS : ∀ (s : State) (hel : s.regs.PSTATE.EL = EL0) (ha : noAArch32Above s.regs) (hv :
      SecurityEncodingValid s.regs) (ns : security0 s.regs = .SS_NonSecure),
      Runs (AArch64_GenerateDebugExceptions ()) s (fun _ t => Frame s t)
  ifetchAcc_run : ∀ {s : State} {acc : AccessDescriptor} (h : ifetchAcc s = some acc),
      Runs (CreateAccDescIFetch ()) s (fun a t =>
        a = acc ∧ Frame s t ∧ accessOf a true = fetchAccess ∧
          a.tagchecked = false ∧ a.transactional = false)
end IsaWitness.Std.UserView

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Regime
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Fetch.FetchTransport` facts whose proofs are in modules not yet
    landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchTransport.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  cfgAt_ns_eq_of_regs : ∀ {s t : State} {va : BitVec 64} (_ss : EvalTo (CurrentSecurityState ()) s
      .SS_NonSecure) (regs : t.regs = s.regs),
      cfgAt t va = cfgAt s va
  cfgAt_regs_only :
      CfgAtRegsOnly
  cfgAt_some_of_regs : ∀ {s t : State} {va : BitVec 64} {c : Cfg} (config : cfgAt s va = some c)
      (regs : t.regs = s.regs),
      cfgAt t va = some c
  inScope_same_regs_mem : ∀ {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
      (scope : InScope s va acc c) (regs : t.regs = s.regs) (mem : t.mem = s.mem),
      InScope t va acc c
  scope_nonsecure_eval : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (scope :
      InScope s va acc c),
      EvalTo (CurrentSecurityState ()) s .SS_NonSecure
  scope_security : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (scope :
      InScope s va acc c),
      SecurityEncodingValid s.regs ∧ security0 s.regs = .SS_NonSecure
end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Fetch.FetchWord` facts whose proofs are in modules not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchWord.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  fetchWord_physBytes : ∀ (s : State) (va : BitVec 64) (c : Cfg) (config : cfgAt s va = some c)
      (aligned : va.toNat % 4 = 0) (w : BitVec 32) (fetched : fetchWord? s va = some w),
      ∃ (pa : Nat) (u : Option LeafUpdate) (b0 b1 b2 b3 : BitVec 8),
        okResult (translate c (memOf s) fetchAccess va) = some (pa, u) ∧ isMMIO pa = false ∧
        (applyUpdate c.ee s.mem u).get? pa = some b0 ∧
        (applyUpdate c.ee s.mem u).get? (pa + 1) = some b1 ∧
        (applyUpdate c.ee s.mem u).get? (pa + 2) = some b2 ∧
        (applyUpdate c.ee s.mem u).get? (pa + 3) = some b3 ∧
        w = BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0
  fetchWord_translateLane : ∀ (s : State) (va : BitVec 64) (c : Cfg) (config : cfgAt s va = some c)
      (aligned : va.toNat % 4 = 0) (pa : Nat) (u : Option LeafUpdate) (ok : okResult (translate c
      (memOf s) fetchAccess va) = some (pa, u)) (i : Nat) (hi : i < 4),
      cfgAt s (va + BitVec.ofNat 64 i) = some c ∧
        okResult (translate c (memOf s) fetchAccess (va + BitVec.ofNat 64 i)) = some (pa + i, u)
  okResult_singleton : ∀ (r : Result) (pa : Nat) (u : Option LeafUpdate) (ok : okResult r = some
      (pa, u)),
      ∃ attrs nG gp, r.alts = [{ outcome := .ok pa attrs nG gp, update := u }]
end IsaWitness.Std.UserView

namespace IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.Mem IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.LdstKit.BigEnd
set_option autoImplicit true in
/-- D830 OPEN obligation: the `LoadStore.Pair` facts whose proofs are in modules not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.LoadStore.Pair.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  bigEndian_run : ∀ (s : State) (el0 : s.regs.PSTATE.EL = 0#2) (nrw : s.regs.PSTATE.nRW = 0#1) (h32
      : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true),
      BigEndian .AccessType_GPR s = .ok (bigEnd s.regs) (bigEndState s)
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.Mem.Store.Atomic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.Atomic` facts whose proofs are in modules not yet
    landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.Atomic.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  bigEndFalse : ∀ {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (I : InScope s
      va acc c) (gpr : acc.acctype = .AccessType_GPR) (h : LdstKit.bigEnd s.regs = false) (regs :
      t.regs = s.regs),
      BigEndian acc.acctype t = .ok false (LdstKit.BigEnd.bigEndState t)
  castWord : ∀ {bits middle : Nat} (same : middle = bits) (word : BitVec bits),
      (Sail.BitVec.castWidth (m := bits) (Sail.BitVec.castWidth (m := middle) word)) = word
  dataAfterRead : ∀ {s t : State} {ad : AddressDescriptor} {acc : AccessDescriptor} {n : Nat} {op :
      MemAtomicOp} {compare operand old : BitVec (8 * n)} (readBytes : ∀ i < n, s.mem.get?
      (ad.paddress.address.toNat + i) = some (old.extractLsb' (8 * i) 8)) (readMem : t.mem = s.mem)
      (readRegs : t.regs = s.regs) (readChoice : t.choiceState = s.choiceState) (readCycles :
      t.cycleCount = s.cycleCount) (readOutput : t.sailOutput = s.sailOutput) (readEvents : ∃ ev,
      t.events = s.events.push ev ∧ memAccesses [ev] = [(false, ad.paddress.address.toNat, n)])
      (hmm : isMMIO ad.paddress.address.toNat = false) (endian : BigEndian acc.acctype t = .ok
      false (LdstKit.BigEnd.bigEndState t)) (quiet : Register.SPESampleInFlight.get s.regs = false),
      Runs (let ret := (do
          let sampled ← readReg Register.SPESampleInFlight
          if sampled then SPESampleLoadStore false acc ad
          pure old : SailM (BitVec (8 * n)))
        if !(result op old compare operand).1 then do
          let be ← BigEndian acc.acctype
          let word := (result op old compare operand).2
          let status ← PhysMemWrite ad n acc none (if be then reverse_endianness word else word)
          let _ ← (if IsFault__2 status then HandleExternalWriteAbort status ad n acc else pure ())
          ret
        else ret) t (DataPost op compare operand s ad.paddress.address.toNat)
  dataRead : ∀ {s : State} {ad : AddressDescriptor} {acc : AccessDescriptor} {n : Nat} (hn : 0 < n)
      (h : DataChunk s.mem ad.paddress.address.toNat n),
      Runs (PhysMemRead ad n acc none) s (fun r t =>
        IsFault__2 r.1 = false ∧
        (∀ i < n, s.mem.get? (ad.paddress.address.toNat + i) = some (r.2.extractLsb' (8 * i) 8)) ∧
        t.mem = s.mem ∧ t.regs = s.regs ∧ t.choiceState = s.choiceState ∧
        t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput ∧
        ∃ e, t.events = s.events.push e ∧ memAccesses [e] = [(false, ad.paddress.address.toNat, n)])
  deadWord : ∀ (site bits : Nat),
      FrameOk (do
        let label ← occLabel site
        (Sail.BitVec.castWidth (m := bits)) <$> undefined_bitvector_at label bits)
  modelResultMatcher : ∀ {α : Type} (op : MemAtomicOp) (add bic eor orr smax smin umax umin swp cas
      gcs : Unit → α),
      MemAtomic.match_3 (fun _ => α) op add bic eor orr smax smin umax umin swp cas gcs =
        result.match_1 (fun _ => α) op add bic eor orr smax smin umax umin swp cas gcs
  narrowWord : ∀ {n : Nat} (x : BitVec (8 * n)),
      Sail.Int.toNatChecked ((Sail.BitVec.length x : Int).ediv 8) = n
end IsaWitness.Std.Mem.Store.Atomic

namespace IsaWitness.Std.Mem.Store
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.ExclusivePayload` facts whose proofs are in modules
    not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.ExclusivePayload.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  alignedGprReadCall : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
      (I : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (M : MemPremises s) (width : n
      = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (aligned : isAligned va n = true) (quantity :
      inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false) (chunks : ∀ alt ∈
      (translate c (memOf s) (accessOf acc true) va).alts, ∃ pa attrs ng gp, alt.outcome = .ok pa
      attrs ng gp ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ ∀ i < n, ∃ b, (applyUpdate c.ee s.mem
      alt.update).get? (pa + i) = some b),
      Runs (Mem.Call.read va n acc).run s
        (ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee n)
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.LoadRead2` facts whose proofs are in modules not yet
    landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.LoadRead2.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  memRead2_quantitySingle_run : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
      {n : Nat} (hi : Bool) (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
      (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (q : inQuantity16 va n) (noHalves :
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (little : runVal
      (BigEndian acc.acctype) s = some false) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) =
      true → IsAligned__1 va (n : Int) = true) (chunk : ∀ alt ∈ (translate c (memOf s) (accessOf
      acc (IsAligned__1 va (n : Int))) va).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n,
      isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧ ∀ i < n, ((applyUpdate c.ee s.mem
      alt.update).get? (pa + i)).isSome),
      Runs (Mem_read__2 va n acc false hi) s
        (fun value t => ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (n :
            Int))) va) c.ee n value t)
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.LoadSingle` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.LoadSingle.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  readSingleChunk_run : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
      (aligned pair : Bool) (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
      (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pairSize : pair = true → n = 8 ∨ n = 16)
      (quantity : inQuantity16 va n) (allGood : ∀ alt ∈ (translate c (memOf s) (accessOf acc
      aligned) va).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) =
      false) ∧ pa + n ≤ 2 ^ 56 ∧ (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa +
      i)).isSome)) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true),
      Runs (AArch64_MemSingle_read__1 va n acc aligned pair) s
        (fun value t => ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n value t)
  transferRead_eq : ∀ (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor) (aligned pair
      atomic : Bool) (status : PhysMemRetStatus) (seed : BitVec (n * 8)) (positive : 0 < n)
      (pairSize : pair = true → n = 8 ∨ n = 16),
      readSinglePhysical ad n acc aligned pair atomic status seed =
        transferRead ad n acc aligned pair atomic status seed
  transferRead_run : ∀ {s : State} {ad : AddressDescriptor} {acc : AccessDescriptor} {n : Nat}
      (aligned pair atomic : Bool) (initialStatus : PhysMemRetStatus) (value : BitVec (n * 8))
      (positive : 0 < n) (pairSize : pair = true → n = 8 ∨ n = 16) (noWrap :
      ad.paddress.address.toNat + n ≤ 2 ^ 56) (regular : ∀ i < n, isMMIO (ad.paddress.address.toNat
      + i) = false) (present : ∀ i < n, ∃ b, s.mem.get? (ad.paddress.address.toNat + i) = some b),
      Runs (transferRead ad n acc aligned pair atomic initialStatus value)
        s (PhysicalReadPost s ad.paddress.address.toNat)
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.MemReadCross` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadCross.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  DataLoadAcc_be : ∀ {acc : AccessDescriptor} (A : DataLoadAcc acc),
      BigEndian acc.acctype = BigEndian .AccessType_GPR
  unalignedFaultsL_run : ∀ {s u : State} {acc : AccessDescriptor} {va : BitVec 64} {n : Int} {c :
      Cfg} (I : InScope s va acc c) (A : DataLoadAcc acc) (hord : (acc.acqsc || acc.acqpc ||
      acc.relsc) = false) (M : MemPremises s) (hu : u.regs = s.regs),
      Runs (AArch64_UnalignedAccessFaults acc va n) u (fun b u' => b = false ∧ Frame u u')
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.MemReadPair` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadPair.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  memRead2_quantity_run : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
      Nat} {hi pair aligned : Bool} (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises
      s) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hp : pair = true → n = 8 ∨ n = 16) (hq :
      inQuantity16 va n) (ha : isAligned va (if pair then n / 2 else n) = aligned) (hv :
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (hle : runVal
      (BigEndian acc.acctype) s = some false) (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc
      aligned) va).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) =
      false) ∧ pa + n ≤ 2 ^ 56 ∧ ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa +
      i)).isSome) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true),
      Runs (Mem_read__2 va n acc pair hi) s
        (fun v u => ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n v u)
  readAlignGate : ∀ {s t : State} {acc : AccessDescriptor} {va : BitVec 64} {n : Nat} {c : Cfg}
      {aligned : Bool} (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s) (hr :
      t.regs = s.regs) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true),
      Runs (if !aligned then AArch64_UnalignedAccessFaults acc va n else pure false)
        t (fun b u => b = false ∧ Frame t u)
  readAlignment : ∀ {va : BitVec 64} {n : Nat} {pair aligned : Bool} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨
      n = 8 ∨ n = 16) (hp : pair = true → n = 8 ∨ n = 16) (ha : isAligned va (if pair then n / 2
      else n) = aligned),
      IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = aligned
  readHalf_eq : ∀ (n : Nat),
      readHalf n = n / 2
  readSecond_quantity : ∀ {va : BitVec 64} {n : Nat} (hn : n = 8 ∨ n = 16) (ha : isAligned va (n /
      2) = true),
      inQuantity16 (Sail.BitVec.addInt va (readHalf n : Int)) (readHalf n)
  unalignedDataLoadFaults_run : ∀ {s t : State} {acc : AccessDescriptor} {va : BitVec 64} {n : Int}
      {c : Cfg} (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s) (hr : t.regs =
      s.regs) (ho : (acc.acqsc || acc.acqpc || acc.relsc) = false),
      Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u)
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.PlanLocality` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.PlanLocality.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  planUpd_outside_leaves : ∀ (ee : Bool) (plan : List (Nat × Option LeafUpdate)) (n key : Nat) (mem
      : Std.ExtHashMap Nat (BitVec 8)) (outside : ∀ u ∈ plan.filterMap Prod.snd, ∀ i < 8, key ≠
      u.addr + i),
      (planUpd ee plan mem n).get? key = mem.get? key
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.ReadPlanCore` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.ReadPlanCore.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  readPlan_entry : ∀ {s : State} {va : BitVec 64} {n : Nat} {plan : List (Nat × Option LeafUpdate)}
      (h : readPlan s va n = some plan) {i : Nat} (hi : i < n),
      readAt? s (va + BitVec.ofNat 64 i) (isAligned va n) = some (plan.getD i (0, none))
  readPlan_entry_mem : ∀ {plan : List (Nat × Option LeafUpdate)} {i : Nat} (h : i < plan.length),
      plan.getD i (0, none) ∈ plan
  readPlan_length : ∀ {s : State} {va : BitVec 64} {n : Nat} {plan : List (Nat × Option
      LeafUpdate)} (h : readPlan s va n = some plan),
      plan.length = n
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.StoreCross` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreCross.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  devpage2_run : ∀ (t : State),
                                     ∃ v : Int,
      ConstrainUnpredictable .Unpredictable_DEVPAGE2 t =
        .ok (if (Sail.Int.toNatChecked v == 0) then Constraint.Constraint_FAULT else
            Constraint.Constraint_NONE)
          (bumpState 1195 t)
  valid_of_okResult : ∀ (c : Cfg) (m : PhysMem) (acc : Access) (x : BitVec 64) {pa : Nat} {U :
      LeafUpdate} (h : okResult (translate c m acc x) = some (pa, some U)),
      U.addr % 8 = 0 ∧ U.old = readDesc m c.ee U.addr ∧
        ∃ db, (db = true → c.dbmWritable U.old.toNat = true) ∧ leafUpdate U.addr U.old c.ha db =
            some U
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.StoreLocal` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreLocal.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  okResult_update_leaf : ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) {pa : Nat} {U :
      LeafUpdate} (h : okResult (translate c m acc va) = some (pa, some U)),
      ∃ r lv d t, c.walkFrom m va 4 c.startLevel c.tableBase0 {} = (r, .ok (lv, U.addr, d, t))
  reads_acc_irrel : ∀ (c : Cfg) (m : PhysMem) (acc1 acc2 : Access) (va : BitVec 64) (hf :
      acc1.fetch = acc2.fetch),
      (translate c m acc1 va).reads = (translate c m acc2 va).reads
  translate_after_updates : ∀ (c : Cfg) (m : PhysMem) (us : List LeafUpdate) (hv : ValidUpdates m c
      us) (acc : Access) (va : BitVec 64),
      (translate c (applyUs c.ee m us) acc va).reads = (translate c m acc va).reads ∧
        (okResult (translate c (applyUs c.ee m us) acc va)).map Prod.fst =
          (okResult (translate c m acc va)).map Prod.fst
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.StoreOrd` facts whose proofs are in modules not yet
    landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreOrd.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  memSet2_alignedTransfer_run : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
      {n : Nat} (pair hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (dataKind :
      acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (notAtomic : acc.atomicop =
      false) (M : MemPremises s) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va
      n = true) (hq : inQuantity16 va n) (permitted : pair = true → (n = 8 ∨ n = 16) ∧ (acc.acqsc
      || acc.acqpc || acc.relsc) = true) (hle : runVal (BigEndian acc.acctype) s = some false)
      (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts, ∃ pa a g p, alt.outcome
      = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) (hv : (acc.acctype ==
      AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false),
      Runs (Mem_set__2 va n acc pair hi v) s
        (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n (BitVec.cast
            (by omega) v) s')
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.StorePair` facts whose proofs are in modules not yet
    landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  FrameOk_undefBV : ∀ (l : ChoiceLabel) (k : Nat),
      FrameOk (undefined_bitvector_at l k : SailM (BitVec k))
  addInt_natCast : ∀ (va : BitVec 64) (k : Nat),
      Sail.BitVec.addInt va (k : Int) = va + BitVec.ofNat 64 k
  applyUpdate_isSome : ∀ (ee : Bool) (M : Std.ExtHashMap Nat (BitVec 8)) (u : Option LeafUpdate) (x
      : Nat) (h : (M.get? x).isSome),
      ((applyUpdate ee M u).get? x).isSome
  byte_extract : ∀ {w : Nat} (v : BitVec w) (H L j : Nat) (hj : 8 * j + 8 ≤ H - L + 1),
      (Sail.BitVec.extractLsb v H L).extractLsb' (8 * j) 8 = v.extractLsb' (L + 8 * j) 8
  inQuantity16_of : ∀ {va : BitVec 64} {n : Nat} (h : va.toNat % 16 + n ≤ 16) (hn : 1 ≤ n),
      inQuantity16 va n
  inQuantity16_of_aligned : ∀ {va : BitVec 64} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n =
      16) (hal : isAligned va n = true),
      inQuantity16 va n
  inScope_transport : ∀ {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (scope :
      InScope s va acc c) (regs : t.regs = s.regs) (reads : (translate c (memOf t) (accessOf acc
      true) va).reads = (translate c (memOf s) (accessOf acc true) va).reads) (hsome : ∀ x,
      (s.mem.get? x).isSome → (t.mem.get? x).isSome),
      InScope t va acc c
  memOf_applyUpdate : ∀ (ee : Bool) (M : Std.ExtHashMap Nat (BitVec 8)) (U : LeafUpdate),
      (fun x => (applyUpdate ee M (some U)).getD x 0) = writeDesc (fun x => M.getD x 0) ee U.addr
          U.new
  memSet2_pairQ_run : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
      (hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises
      s) (hn8 : n = 8 ∨ n = 16) (hal2 : va.toNat % (n / 2) = 0) (hq : inQuantity16 va n) (hle :
      runVal (BigEndian acc.acctype) s = some false) (hall : ∀ alt ∈ (translate c (memOf s)
      (accessOf acc true) va).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa +
      i) = false) ∧ pa + n ≤ 2 ^ 56) (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16
      && IsAligned__1 va 8) = false := by assumption),
      Runs (Mem_set__2 va n acc true hi v) s
        (fun _ s' => PairPost s (translate c (memOf s) (accessOf acc true) va) c.ee n (BitVec.cast
            (by omega) v) s')
  runVal_regs : ∀ {α : Type} {q : SailM α} {s t : State} (det : DetH q q s Eq) (regs : t.regs =
      s.regs),
      runVal q t = runVal q s
  storeBytes_eq_range : ∀ {n : Nat} (M : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) (v : BitVec (8 *
      n)),
      storeBytes M pa v = (List.range n).foldl (fun m j => m.insert (pa + j) (v.extractLsb' (8 * j)
          8)) M
  storeBytes_getElem?_out : ∀ {n : Nat} (M : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) (v : BitVec
      (8 * n)) (x : Nat) (h : ∀ i < n, pa + i ≠ x),
      (storeBytes M pa v)[x]? = M[x]?
  storePair_run : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat} (v :
      BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc) (Mlse2 : featureAt s.regs
      .FEAT_LSE2 = true) (Mmte2 : featureAt s.regs .FEAT_MTE2 = false) (hn8 : n = 8 ∨ n = 16) (hq :
      inQuantity16 va n) (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts, ∃ pa
      a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56),
      Runs (AArch64_MemSingle_set__1 va n acc true true v) s
        (fun _ s' => PairPost s (translate c (memOf s) (accessOf acc true) va) c.ee n
            (Sail.BitVec.castWidth v) s')
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.StorePairU` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePairU.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  memSet2_unalignedPairQ_run : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n
      : Nat} (hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc) (M :
      MemPremises s) (hn8 : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = false) (hq :
      inQuantity16 va n) (hle : runVal (BigEndian acc.acctype) s = some false) (hall : ∀ alt ∈
      (translate c (memOf s) (accessOf acc false) va).alts, ∃ pa a g p, alt.outcome = .ok pa a g p
      ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) (hv : (acc.acctype ==
      AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by assumption),
      Runs (Mem_set__2 va n acc true hi v) s
        (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc false) va) c.ee n
            (BitVec.cast (by omega) v) s')
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
open IsaWitness.Std
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.StoreProof` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  FrameOk_undefConstraint : ∀ (l : ChoiceLabel),
      FrameOk (undefined_Constraint l ())
  FrameOk_undefPMRS : ∀ (l : ChoiceLabel),
      FrameOk (undefined_PhysMemRetStatus l ())
  ReadPost_before : ∀ {s t s' : State} {r : Result} {ee : Bool} {n : Nat} {v : BitVec (n * 8)} (F :
      Frame s t) (h : ReadPost t r ee n v s'),
      ReadPost s r ee n v s'
  ReadPost_cast : ∀ {s t : State} {r : Result} {ee : Bool} {n : Nat} {v : BitVec (n * 8)} (h :
      ReadPost s r ee n v t),
      ReadPost s r ee n (Sail.BitVec.castWidth (m := n * 8) v) t
  Runs_ofOk : ∀ {α : Type} {m : SailM α} {s : State} {v : α} {P : α → State → Prop} (h : m s = .ok
      v s) (k : P v s),
      Runs m s P
  StoreAcc_be : ∀ {acc : AccessDescriptor} (A : StoreAcc acc),
      BigEndian acc.acctype = BigEndian .AccessType_GPR
  StorePost_before : ∀ {s t s' : State} {r : Result} {ee : Bool} {n : Nat} {v : BitVec (8 * n)} (F
      : Frame s t) (h : StorePost t r ee n v s'),
      StorePost s r ee n v s'
  byte_eq : ∀ {n : Nat} (v : BitVec (n * 8)) (j : Nat),
      (Sail.BitVec.castWidth (m := 8 * 1) (Sail.BitVec.extractLsb v (Int.toNatChecked (8 * (j :
          Int) + 7))
          (Int.toNatChecked (8 * (j : Int))))).extractLsb' 0 8 =
        (Sail.BitVec.castWidth (m := 8 * n) v).extractLsb' (8 * j) 8
  castWidth_eq_cast : ∀ {a b : Nat} (h : a = b) (x : BitVec a),
      Sail.BitVec.castWidth (m := b) x = x.cast h
  extractLsb'_castWidth : ∀ {a b : Nat} (h : a = b) (x : BitVec a) (st : Nat),
      (Sail.BitVec.castWidth (m := b) x).extractLsb' st 8 = x.extractLsb' st 8
  frame_bigEndState : ∀ (t : State),
      Frame t (LdstKit.BigEnd.bigEndState t)
  frame_bump : ∀ (k : Nat) (t : State),
      Frame t (bumpState k t)
  frame_skip : ∀ (ks : List Nat) (t : State),
      Frame t (skipState ks t)
  isAligned1_of : ∀ (va : BitVec 64) (n : Nat) (hn : 0 < n) (h : va.toNat % n = 0),
      IsAligned__1 va (n : Int) = true
  physMemWrite_run : ∀ (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor) (data : BitVec
      (8 * n)) (t : State) (hG : ((n == 4) && (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address 55 16) == Sail.BitVec.castWidth (m := 40)
      (ZeroExtend1 (m := 40) GIC_BASE))) = false) (hU : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address 55 16) == Sail.BitVec.castWidth (m := 40)
      (ZeroExtend1 (m := 40) UART_BASE)) = false),
      Runs (PhysMemWrite ad n acc none data) t (fun st t' => IsFault__2 st = false ∧
        t'.mem = storeBytes t.mem ad.paddress.address.toNat data ∧ t'.regs = t.regs ∧
        t'.choiceState = t.choiceState ∧ t'.cycleCount = t.cycleCount ∧ t'.sailOutput =
            t.sailOutput ∧
        t'.tags = t.tags ∧ ∃ e, t'.events = t.events.push e ∧ memAccesses [e] = [(true,
            ad.paddress.address.toNat, n)])
  runs_map : ∀ {α β : Type} {f : α → β} {x : SailM α} {s : State} {P : β → State → Prop} (h : Runs
      x s (fun a t => P (f a) t)),
      Runs (f <$> x) s P
  sailMemWrite_run : ∀ {n : Nat} (req : Mem_write_request n 64 (BitVec 56) (Option TranslationInfo)
      arm_acc_type) (v : BitVec (8 * n)) (hv : req.value = some v) (t : State),
      (PreSail.sail_mem_write req : SailM (Sail.Result (Option Bool) Fault)) t = .ok
          (Sail.Result.Ok (some true))
        { t with events := t.events.push (.memWrite req.pa.toNat n (req.va.map (·.toNat))
            req.access_kind req.value
            req.tag),
                 mem := (List.ofFn fun i : Fin n => (req.pa.toNat + i.val, v.extractLsb' (8 *
                     i.val) 8)).foldl
                   (fun m p => m.insert p.1 p.2) t.mem }
  slice_ne : ∀ (x : BitVec 56) (K : BitVec 40) (h : x.toNat >>> 16 ≠ K.toNat),
      (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb x 55 16) == K) = false
  storeSingle_run : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
      (aligned : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc) (Mlse2 :
      featureAt s.regs .FEAT_LSE2 = true) (Mmte2 : featureAt s.regs .FEAT_MTE2 = false) (hn : n = 1
      ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hq : inQuantity16 va n) (hall : ∀ alt ∈ (translate c
      (memOf s) (accessOf acc aligned) va).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n,
      isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56),
      Runs (AArch64_MemSingle_set__1 va n acc aligned false v) s
        (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n
            (Sail.BitVec.castWidth v) s')
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Memory.Internal.StoreUnaligned` facts whose proofs are in modules
    not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreUnaligned.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  alignmentEnforced_det : ∀ (s0 : State) (hel : s0.regs.PSTATE.EL = 0#2),
      DetH (AlignmentEnforced ()) (AlignmentEnforced ()) s0 (fun x y => x = y)
  isAligned1_false : ∀ (va : BitVec 64) (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (h
      : isAligned va n = false),
      IsAligned__1 va (n : Int) = false
  memSet2_unalignedQ_run : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
      Nat} (hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc) (M :
      MemPremises s) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = false)
      (hq : inQuantity16 va n) (hle : runVal (BigEndian acc.acctype) s = some false) (hall : ∀ alt
      ∈ (translate c (memOf s) (accessOf acc false) va).alts, ∃ pa a g p, alt.outcome = .ok pa a g
      p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) (hv : (acc.acctype ==
      AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by assumption),
      Runs (Mem_set__2 va n acc false hi v) s
        (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc false) va) c.ee n
            (BitVec.cast (by omega) v) s')
  runs_of_runVal : ∀ {α : Type} {m : SailM α} {s u : State} {v : α} (det : DetH m m s (fun x y => x
      = y)) (hv : runVal m s = some v) (hu : u.regs = s.regs) {P : α → State → Prop} (k : ∀ u',
      Frame u u' → P v u'),
      Runs m u P
  unalignedFaults_run : ∀ {s u : State} {acc : AccessDescriptor} {va : BitVec 64} {n : Int} {c :
      Cfg} (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s) (hu : u.regs = s.regs),
      Runs (AArch64_UnalignedAccessFaults acc va n) u (fun b u' => b = false ∧ Frame u u')
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.SysTable
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open Forms.AddSubShift
set_option autoImplicit true in
/-- D830 OPEN obligation: the `SysTableRows` facts whose proofs are in modules not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.SysTableRows.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  xSetSpec : ∀ (t : BitVec 5) (v : BitVec 64) (s : State),
      X_set t.toNat 64 v s = .ok () { s with regs := writeX64 t v s.regs }
end IsaWitness.Std.SysTable

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Translate
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Translate.Internal.L2.AFDB` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.AFDB.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  afAllowed_ok : ∀ (f : FaultRecord) (s0 : State),
      RegsRuns (AArch64_SettingAccessFlagPermitted f) s0 (afAllowed f)
  dbAllowed_ok : ∀ (f : FaultRecord) (s0 : State),
      RegsRuns (AArch64_SettingDirtyStatePermitted f) s0 (dbAllowed f)
end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Translate
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Translate.Internal.L2.Igp` facts whose proofs are in modules not yet
    landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Igp.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  regsAt_data : ∀ {acc : AccessDescriptor} (h : (acc.acctype == AccessType.AccessType_IFETCH) =
      false) (d : BitVec 64) (t : State),
      regsAt acc d t = t
end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Loop.StageLoopBodies
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Translate.Internal.L2.Loop` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Loop.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  FrameEv_then_upd : ∀ {ee : Bool} {s t u : State} {e1 e2 : List Event} {up : Option LeafUpdate}
      (h1 : FrameEv s t e1) (h2 : FrameUpd ee t u e2 up),
      FrameUpd ee s u (e1 ++ e2) up
  s1_body_clamp : ∀ (regime : Regime) (va : BitVec 64) (aligned : Bool) (acc : AccessDescriptor) (w
      : S1TTWParams) (mn mx : Int) (h3 : mn ≤ (w.txsz.toNat : Int)) (h4 : (w.txsz.toNat : Int) ≤
      mx),
      s1_loop0_body regime va aligned acc w mn mx = s1_loop0_body regime va aligned acc w
          (w.txsz.toNat : Int)
        (w.txsz.toNat : Int)
end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Translate
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Translate.Internal.L2.Pre` facts whose proofs are in modules not yet
    landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Pre.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  txsz_clamp : ∀ (w : S1TTWParams) (mn mx : Int) (h3 : mn ≤ (w.txsz.toNat : Int)) (h4 :
      (w.txsz.toNat : Int) ≤ mx) {α : Type} (a b : α) (k : α),
      (if (decide ((w.txsz.toNat : Int) < mn)) = true then a else if (decide ((w.txsz.toNat : Int)
          > mx)) = true then b
        else k) = k
end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Translate
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Translate.Internal.L2.S1Top` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.S1Top.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  FrameOk_undefAccD : ∀ (l : ChoiceLabel),
      FrameOk (undefined_AccessDescriptor l ())
  FrameOk_undefTLBL : ∀ (l : ChoiceLabel),
      FrameOk (undefined_TLBLine l ())
  FrameOk_undefTTWS : ∀ (l : ChoiceLabel),
      FrameOk (undefined_TTWState l ())
  FrameUpd_then_frame : ∀ {ee : Bool} {s t u : State} {e : List Event} {up : Option LeafUpdate} (h1
      : FrameUpd ee s t e up) (h2 : Frame t u),
      FrameUpd ee s u e up
  Runs_ofEvalTo : ∀ {α : Type} {m : SailM α} {s0 t : State} {v : α} (h : EvalTo m s0 v) (ht :
      t.regs = s0.regs) {P : α → State → Prop} (k : ∀ u, Frame t u → P v u),
      Runs m t P
  memAccesses_append : ∀ (a b : List Event),
      memAccesses (a ++ b) = memAccesses a ++ memAccesses b
end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Translate
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Translate.Internal.L2.Tail` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Tail.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  createAddress_run : ∀ (va : BitVec 64) (pa : FullAddress) (attrs : MemoryAttributes) (s : State),
      Runs (CreateAddressDescriptor va pa attrs) s (fun ad t =>
        Frame s t ∧ ad.vaddress = va ∧ ad.paddress = pa ∧
        ad.memattrs = attrs ∧ ad.fault.statuscode = Fault.Fault_None)
  normalNC_run : ∀ (s : State),
      Runs (NormalNCMemAttr ()) s (fun m t => Frame s t ∧
        m.memtype = MemType.MemType_Normal ∧ m.shareability = Shareability.Shareability_OSH ∧
        m.tags = MemTagType.MemTag_Untagged ∧ m.notagaccess = false ∧
        m.inner.attrs = MemAttr_NC ∧ m.outer.attrs = MemAttr_NC)
end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Translate
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Translate.Internal.L2.TopAddr` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopAddr.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  translateAddress : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (I : InScope
      s va acc c) (hk : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype =
      AccessType.AccessType_IFETCH ∨ acc.acctype = AccessType.AccessType_ASIMD) (aligned : Bool)
      (size : Int),
      Runs (AArch64_TranslateAddress va acc aligned size) s (fun ad u =>
        let R := translate c (memOf s) (accessOf acc aligned) va
        ∃ alt ∈ R.alts, ∃ evs, Agrees s va acc c alt.outcome ad ∧ FrameUpd c.ee (leafBase acc R s)
            u evs alt.update ∧
          memAccesses evs = accessesOf R alt.update)
  translateEquiv :
      TranslateEquiv
end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Translate
open IsaWitness.Std.Regime
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Translate.Internal.L2.TopFrame` facts whose proofs are in modules
    not yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopFrame.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  el2Enabled_frame : ∀ (s : State),
      Frame s (el2Enabled s).2
  elUsing_frame : ∀ (el : BitVec 2) (s : State),
      Frame s (elUsing el s).2
end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Translate
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Translate.Internal.L2.TopFull` facts whose proofs are in modules not
    yet landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopFull.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  FrameOk_undefSS : ∀ (l : ChoiceLabel),
      FrameOk (undefined_SecurityState l ())
  Runs_regsQ : ∀ {α : Type} {m : SailM α} {s0 s : State} {Q : α → Prop} (h : RegsQ m s0 Q) (hs :
      s.regs = s0.regs) {P : α → State → Prop} (k : ∀ v t, Frame s t → Q v → P v t),
      Runs m s P
  createFaulty_q : ∀ (va : BitVec 64) (f : FaultRecord) (s0 : State),
      RegsQ (CreateFaultyAddressDescriptor va f) s0 (fun ad => ad.fault = f)
  noFault1_fields_q : ∀ (acc : AccessDescriptor) (s0 : State),
      RegsQ (NoFault__1 acc) s0 (fun f =>
        f.statuscode = .Fault_None ∧ f.access = acc ∧ f.secondstage = false ∧ f.gpcf.gpf =
            .GPCF_None)
  noFault1_q : ∀ (acc : AccessDescriptor) (s0 : State),
      RegsQ (NoFault__1 acc) s0 (fun f => f.statuscode = Fault.Fault_None ∧ f.access = acc)
end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Translate
set_option autoImplicit true in
/-- D830 OPEN obligation: the `Translate.Internal.WpDet` facts whose proofs are in modules not yet
    landed. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.WpDet.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  EvalTo_ofDetH : ∀ {α : Type} {m : SailM α} {s0 s : State} {v : α} (h : DetH m m s0 (fun a b => a
      = b)) (hv : runVal m s = some v) (hs : s.regs = s0.regs),
      EvalTo m s0 v
  el2Enabled_det : ∀ (s0 : State),
      DetH (EL2Enabled ()) (EL2Enabled ()) s0 (fun a b => a = b)
end IsaWitness.Std.Translate.Proof
