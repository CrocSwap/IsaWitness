/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryInterruptLevel
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Exception.Internal.BranchPc
public import IsaWitness.ModelIface.Arch.Exception.AbortSyncTargetFrame
public import IsaWitness.ModelIface.Arch.Exception.AbortSErrorOffsetFrame
public import IsaWitness.ModelIface.Arch.Exception.AbortGPCQueryFrame
public import IsaWitness.ModelIface.Arch.Exception.AbortGPCEncodingFrame
public import IsaWitness.ModelIface.Arch.Exception.AbortLDFSCFrame

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem elevated_noUser (action : SailM Unit) (noUser : NoUser action) : ElevatedUser action
    := by
  intro s err t _ actual
  exact (noUser s err t actual).elim

local macro "fetch_entry_step" : tactic => `(tactic| first
  | with_reducible exact elevated_terminal _ _ _ _
  | with_reducible refine elevated_bind ?_ (fun _ => ?_)
  | with_reducible refine elevated_ite _ _ _ ?_ ?_
  | with_reducible exact elevated_noUser _ (nu_pure _)
  | with_reducible refine prefix_bind ?_ (fun _ => ?_)
  | with_reducible refine prefix_ite _ _ _ ?_ ?_
  | with_reducible exact prefix_read _
  | with_reducible exact prefix_pure _
  | with_reducible exact pollRoute_el2Enabled
  | with_reducible exact pollRoute_addr
  | with_reducible exact pollRoute_syndrome _
  | exact prefix_ok _ (fun _ => ⟨_, _, rfl, rfl⟩))

source_no_user abortSyndrome_noUser : fun kind fault va target =>
  AArch64_AbortSyndrome kind fault va target

private theorem abortSyndrome_prefix (kind : Exception) (fault : FaultRecord)
    (va : BitVec 64) (target : BitVec 2) :
    GoodPrefix (AArch64_AbortSyndrome kind fault va target) :=
  ⟨abortSyndrome_noUser kind fault va target, fun s =>
    congrArg (fun fields => entryLevelControls {s with regs := fields.1})
      (absyn_frame kind fault va target s)⟩

private theorem prefixSyncAbortTarget (fault : FaultRecord) :
    GoodPrefix (AArch64_SyncExternalAbortTarget fault) :=
  ⟨syncAbortTarget_noUser fault, syncAbortTarget_frame fault⟩

private theorem prefixRouteSErrorOffset (target : BitVec 2) :
    GoodPrefix (AArch64_RouteToSErrorOffset target) :=
  ⟨routeSErrorOffset_noUser target, routeSErrorOffset_frame target⟩

private theorem prefixTakeExceptionEvent (fault : Option FaultRecord) :
    GoodPrefix (take_exception fault) :=
  prefix_ok _ (fun _ => ⟨_, _, rfl, rfl⟩)

local macro "abort_entry_step" : tactic => `(tactic| first
  | fetch_entry_step
  | exact pollRoute_assert _ _
  | exact pollRoute_feature _
  | exact pollRoute_occ _
  | exact pollRoute_undefBool _
  | exact pollRoute_undefBV _ _
  | exact abortSyndrome_prefix _ _ _ _
  | exact prefixSyncAbortTarget _
  | exact prefixRouteSErrorOffset _
  | exact prefixTakeExceptionEvent _
  | exact pollRoute_aarch32 _
  | with_reducible exact elevated_noUser _ (nu_pure _)
  | unfold IsExternalAbort__1
  | unfold IsExternalAbort
  | unfold IsSecondStage
  | unfold HaveDoubleFaultExt
  | unfold HaveRME
  | unfold HaveNV2Ext)

private theorem instructionAbort_elevated (va : BitVec 64) (fault : FaultRecord) :
    ElevatedUser (AArch64_InstructionAbort va fault) := by
  unfold AArch64_InstructionAbort
  repeat (any_goals abort_entry_step)

private theorem dataAbort_elevated (va : BitVec 64) (fault : FaultRecord) :
    ElevatedUser (AArch64_DataAbort va fault) := by
  unfold AArch64_DataAbort
  repeat (any_goals abort_entry_step)


private theorem prefixReportGPC (fault : FaultRecord) : GoodPrefix (ReportAsGPCException fault) :=
  ⟨reportGPC_noUser fault, reportGPC_frame fault⟩

source_no_user abortUsingA32_noUser : UsingAArch32 ()

private theorem prefixAbortUsingA32 : GoodPrefix (UsingAArch32 ()) :=
  ⟨abortUsingA32_noUser, fun s =>
    congrArg (fun regs => entryLevelControls {s with regs := regs}) (ua32_regs s)⟩

private theorem prefixDebugFault (fault : FaultRecord) : GoodPrefix (IsDebugException fault) :=
  prefix_bind (pollRoute_assert _ _) fun _ => prefix_pure _

private theorem prefixIPAValid (fault : FaultRecord) : GoodPrefix (IPAValid fault) :=
  prefix_bind (pollRoute_assert _ _) fun _ => prefix_pure _

private theorem prefixEncodeGPC (fault : GPCFRecord) : GoodPrefix (EncodeGPCSC fault) :=
  ⟨gpcEncoding_noUser fault, gpcEncoding_frame fault⟩

private theorem prefixEncodeLDFSC (fault : Fault) (level : Int) : GoodPrefix (EncodeLDFSC fault
    level) :=
  ⟨ldfsc_noUser fault level, ldfsc_frame fault level⟩

local macro "abort_extra_step" : tactic => `(tactic| first
  | abort_entry_step
  | exact prefixReportGPC _
  | exact prefixAbortUsingA32
  | exact prefixDebugFault _
  | exact prefixIPAValid _
  | exact prefixEncodeGPC _
  | exact prefixEncodeLDFSC _ _
  | unfold __UNKNOWN_bits
  | unfold __UNKNOWN_bit
  | unfold HaveAtomicExt
  | unfold HaveAccessFlagUpdateExt
  | unfold HaveDirtyBitModifierExt)

private theorem breakpoint_elevated (fault : FaultRecord) :
    ElevatedUser (AArch64_BreakpointException fault) := by
  unfold AArch64_BreakpointException
  repeat (any_goals abort_extra_step)

private theorem vectorCatch_elevated (fault : FaultRecord) :
    ElevatedUser (AArch64_VectorCatchException fault) := by
  unfold AArch64_VectorCatchException
  repeat (any_goals abort_extra_step)

private theorem watchpoint_elevated (va : BitVec 64) (fault : FaultRecord) :
    ElevatedUser (AArch64_WatchpointException va fault) := by
  unfold AArch64_WatchpointException
  repeat (any_goals abort_extra_step)

private theorem gpc_elevated (va : BitVec 64) (fault : FaultRecord) :
    ElevatedUser (TakeGPCException va fault) := by
  unfold TakeGPCException
  repeat (any_goals abort_extra_step)

theorem abort_elevated (va : BitVec 64) (fault : FaultRecord) :
    ElevatedUser (AArch64_Abort va fault) := by
  unfold AArch64_Abort
  repeat (any_goals (first
    | abort_extra_step
    | exact breakpoint_elevated _
    | exact vectorCatch_elevated _
    | exact watchpoint_elevated _ _
    | exact gpc_elevated _ _
    | exact instructionAbort_elevated _ _
    | exact dataAbort_elevated _ _))



end IsaWitness.Std.Exception
end
