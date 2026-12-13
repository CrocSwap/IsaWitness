/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.RepSplit
import IsaWitness.ModelIface.Arch.Exception.Defs.RepSplit
public import IsaWitness.ModelIface.Arch.Exception.Internal.Seg4Split
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! `seg4pre` split at the branch-record step and `AArch64_ReportException` split after the ESR
write (generated
by mkrep.py from the model text). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
section
open signal
open option
open exception
open arm_acc_type
open __InstrEnc
open WFxType
open VFPNegMul
open VCGTtype
open VCGEType
open VBitOps
open VBitOp
open VARange
open Unpredictable
open TranslationStage
open TimeStamp
open TMFailure
open TLBIOp
open TLBIMemAttr
open TLBILevel
open TGx
open SystemHintOp
open Signal
open ShiftType
open Shareability
open SecurityState
open SVECmp
open SRType
open SMEExceptionType
open SDFType
open RestrictType
open Register
open Regime
open ReduceOp
open PrivilegeLevel
open PrefetchHint
open PSTATEField
open PGSe
open PASpace
open PARTIDspaceType
open OpType
open MoveWideOp
open MemType
open MemTagType
open MemOp
open MemAtomicOp
open MOPSStage
open MBReqTypes
open MBReqDomain
open LogicalOp
open InterruptID
open InstrSet
open ImmediateOp
open GPCF
open GCSInstruction
open Feature
open Fault
open FPUnaryOp
open FPType
open FPRounding
open FPMaxMinOp
open FPExc
open FPConvOp
open ExtendType
open ExceptionalOccurrenceTargetState
open Exception
open ErrorState
open DeviceType
open DescriptorType
open DSBAlias
open CrossTriggerIn
open CountOp
open Constraint
open CompareOp
open CacheType
open CachePASpace
open CacheOpScope
open CacheOp
open BranchType
open BarrierExt
open Barrier
open ArchVersion
open AccessType
open ATAccess

theorem seg4pre_split (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (vo : Int) :
    seg4pre el rec ret vo = (seg4rep el rec >>= fun _ => seg4brbe el rec ret vo) := by
  simp only [seg4pre, seg4rep, seg4brbe, bind_assoc, ite_bind_eq, pure_bind] <;> rfl

theorem report_split (rec : ExceptionRecord) (el : BitVec 2) :
    AArch64_ReportException rec el = (repHead rec el >>= fun _ => repTail rec el) := by
  simp only [AArch64_ReportException, repHead, repTail, bind_assoc, pure_bind] <;> rfl

end
end IsaWitness.Std.Exception
