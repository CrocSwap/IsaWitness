module public import Sail
public import ArmFull.Defs
public import ArmFull.SpecializationV1
public import ArmFull.AbstractReal
public import ArmFull.ArmExtrasFork
public import ArmFull.Fn.M0069
public import ArmFull.Fn.M0078
public import ArmFull.Fn.M0079
public import ArmFull.Fn.M0080 set_option backward.proofsInPublic true @[expose] public section

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ConcurrencyInterfaceV1

namespace ArmFull

variable {real : Type} [Sail.SailReal real]

open ConcurrencyInterfaceV1

namespace Functions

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

noncomputable def _set_PMCEID2_Type_IDhi0 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi0 r v)


noncomputable def _set_PMCEID3_Type_IDhi0 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi0 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi1 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi1 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi1 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi1 r v)


noncomputable def _set_PMCEID2_Type_IDhi1 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi1 r v)


noncomputable def _set_PMCEID3_Type_IDhi1 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi1 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi10 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi10 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi10 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi10 r v)


noncomputable def _set_PMCEID2_Type_IDhi10 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi10 r v)


noncomputable def _set_PMCEID3_Type_IDhi10 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi10 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi11 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi11 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi11 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi11 r v)


noncomputable def _set_PMCEID2_Type_IDhi11 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi11 r v)


noncomputable def _set_PMCEID3_Type_IDhi11 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi11 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi12 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi12 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi12 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi12 r v)


noncomputable def _set_PMCEID2_Type_IDhi12 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi12 r v)


noncomputable def _set_PMCEID3_Type_IDhi12 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi12 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi13 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi13 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi13 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi13 r v)


noncomputable def _set_PMCEID2_Type_IDhi13 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi13 r v)


noncomputable def _set_PMCEID3_Type_IDhi13 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi13 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi14 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi14 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi14 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi14 r v)


noncomputable def _set_PMCEID2_Type_IDhi14 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi14 r v)


noncomputable def _set_PMCEID3_Type_IDhi14 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi14 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi15 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi15 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi15 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi15 r v)


noncomputable def _set_PMCEID2_Type_IDhi15 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi15 r v)


noncomputable def _set_PMCEID3_Type_IDhi15 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi15 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi16 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi16 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi16 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi16 r v)


noncomputable def _set_PMCEID2_Type_IDhi16 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi16 r v)


noncomputable def _set_PMCEID3_Type_IDhi16 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi16 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi17 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi17 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi17 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi17 r v)


noncomputable def _set_PMCEID2_Type_IDhi17 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi17 r v)


noncomputable def _set_PMCEID3_Type_IDhi17 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi17 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi18 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi18 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi18 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi18 r v)


noncomputable def _set_PMCEID2_Type_IDhi18 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi18 r v)


noncomputable def _set_PMCEID3_Type_IDhi18 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi18 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi19 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi19 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi19 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi19 r v)


noncomputable def _set_PMCEID2_Type_IDhi19 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi19 r v)


noncomputable def _set_PMCEID3_Type_IDhi19 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi19 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi2 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi2 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi2 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi2 r v)


noncomputable def _set_PMCEID2_Type_IDhi2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi2 r v)


noncomputable def _set_PMCEID3_Type_IDhi2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi2 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi20 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi20 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi20 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi20 r v)


noncomputable def _set_PMCEID2_Type_IDhi20 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi20 r v)


noncomputable def _set_PMCEID3_Type_IDhi20 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi20 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi21 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi21 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi21 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi21 r v)


noncomputable def _set_PMCEID2_Type_IDhi21 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi21 r v)


noncomputable def _set_PMCEID3_Type_IDhi21 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi21 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi22 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi22 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi22 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi22 r v)


noncomputable def _set_PMCEID2_Type_IDhi22 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi22 r v)


noncomputable def _set_PMCEID3_Type_IDhi22 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi22 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi23 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi23 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi23 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi23 r v)


noncomputable def _set_PMCEID2_Type_IDhi23 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi23 r v)


noncomputable def _set_PMCEID3_Type_IDhi23 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi23 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi24 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi24 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi24 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi24 r v)


noncomputable def _set_PMCEID2_Type_IDhi24 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi24 r v)


noncomputable def _set_PMCEID3_Type_IDhi24 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi24 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi25 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi25 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi25 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi25 r v)


noncomputable def _set_PMCEID2_Type_IDhi25 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi25 r v)


noncomputable def _set_PMCEID3_Type_IDhi25 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi25 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi26 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi26 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi26 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi26 r v)


noncomputable def _set_PMCEID2_Type_IDhi26 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi26 r v)


noncomputable def _set_PMCEID3_Type_IDhi26 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi26 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi27 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi27 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi27 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi27 r v)


noncomputable def _set_PMCEID2_Type_IDhi27 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi27 r v)


noncomputable def _set_PMCEID3_Type_IDhi27 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi27 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi28 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi28 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi28 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi28 r v)


noncomputable def _set_PMCEID2_Type_IDhi28 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi28 r v)


noncomputable def _set_PMCEID3_Type_IDhi28 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi28 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi29 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi29 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi29 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi29 r v)


noncomputable def _set_PMCEID2_Type_IDhi29 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi29 r v)


noncomputable def _set_PMCEID3_Type_IDhi29 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi29 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi3 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi3 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi3 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi3 r v)


noncomputable def _set_PMCEID2_Type_IDhi3 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi3 r v)


noncomputable def _set_PMCEID3_Type_IDhi3 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi3 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi30 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi30 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi30 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi30 r v)


noncomputable def _set_PMCEID2_Type_IDhi30 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi30 r v)


noncomputable def _set_PMCEID3_Type_IDhi30 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi30 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi31 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi31 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi31 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi31 r v)


noncomputable def _set_PMCEID2_Type_IDhi31 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi31 r v)


noncomputable def _set_PMCEID3_Type_IDhi31 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi31 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi4 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi4 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi4 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi4 r v)


noncomputable def _set_PMCEID2_Type_IDhi4 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi4 r v)


noncomputable def _set_PMCEID3_Type_IDhi4 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi4 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi5 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi5 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi5 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi5 r v)


noncomputable def _set_PMCEID2_Type_IDhi5 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi5 r v)


noncomputable def _set_PMCEID3_Type_IDhi5 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi5 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi6 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi6 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi6 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi6 r v)


noncomputable def _set_PMCEID2_Type_IDhi6 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi6 r v)


noncomputable def _set_PMCEID3_Type_IDhi6 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi6 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi7 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi7 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi7 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi7 r v)


noncomputable def _set_PMCEID2_Type_IDhi7 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi7 r v)


noncomputable def _set_PMCEID3_Type_IDhi7 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi7 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi8 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi8 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi8 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi8 r v)


noncomputable def _set_PMCEID2_Type_IDhi8 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi8 r v)


noncomputable def _set_PMCEID3_Type_IDhi8 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi8 r v)


noncomputable def _set_PMCEID1_EL0_Type_IDhi9 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID1_EL0_Type_IDhi9 r v)


noncomputable def _set_PMCEID0_EL0_Type_IDhi9 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_PMCEID0_EL0_Type_IDhi9 r v)


noncomputable def _set_PMCEID2_Type_IDhi9 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID2_Type_IDhi9 r v)


noncomputable def _set_PMCEID3_Type_IDhi9 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCEID3_Type_IDhi9 r v)


noncomputable def __get_selected_SPMACCESSR_EL3_field (_ : Unit) : SailM (BitVec 2) := do
  let w__0 ← (( do readReg SPMSELR_EL0 ) : SailM (BitVec 64) )
  let idx : Int := ((BitVec.toNat (_get_SPMSELR_EL0_Type_SYSPMUSEL w__0)) *i 2)
  let w__1 ← (( do readReg SPMACCESSR_EL3 ) : SailM (BitVec 64) )
  (pure ((BitVec.slice w__1 (Sail.Int.toNatChecked (idx)) 2)))


noncomputable def _set_ID_AA64ZFR0_EL1_Type_B16B16 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64ZFR0_EL1_Type_B16B16 r v)


noncomputable def _set_ID_AA64SMFR0_EL1_Type_B16B16 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64SMFR0_EL1_Type_B16B16 r v)


noncomputable def _set_ID_AA64ZFR0_EL1_Type_BitPerm (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64ZFR0_EL1_Type_BitPerm r v)


noncomputable def _set_ID_AA64ZFR0_EL1_Type_F32MM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64ZFR0_EL1_Type_F32MM r v)


noncomputable def _set_ID_AA64ZFR0_EL1_Type_F64MM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64ZFR0_EL1_Type_F64MM r v)


noncomputable def _set_ID_AA64ZFR0_EL1_Type_SVEver (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64ZFR0_EL1_Type_SVEver r v)


noncomputable def _set_ID_AA64SMFR0_EL1_Type_B16F32 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64SMFR0_EL1_Type_B16F32 r v)


noncomputable def _set_ID_AA64SMFR0_EL1_Type_BI32I32 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64SMFR0_EL1_Type_BI32I32 r v)


noncomputable def _set_ID_AA64SMFR0_EL1_Type_F16F16 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64SMFR0_EL1_Type_F16F16 r v)


noncomputable def _set_ID_AA64SMFR0_EL1_Type_F16F32 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64SMFR0_EL1_Type_F16F32 r v)


noncomputable def _set_ID_AA64SMFR0_EL1_Type_F32F32 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64SMFR0_EL1_Type_F32F32 r v)


noncomputable def _set_ID_AA64SMFR0_EL1_Type_F64F64 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64SMFR0_EL1_Type_F64F64 r v)


noncomputable def _set_ID_AA64SMFR0_EL1_Type_I16I32 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64SMFR0_EL1_Type_I16I32 r v)


noncomputable def _set_ID_AA64SMFR0_EL1_Type_I16I64 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64SMFR0_EL1_Type_I16I64 r v)


noncomputable def _set_ID_AA64SMFR0_EL1_Type_I8I32 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64SMFR0_EL1_Type_I8I32 r v)


noncomputable def _set_ID_AA64SMFR0_EL1_Type_SMEver (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_ID_AA64SMFR0_EL1_Type_SMEver r v)


noncomputable def _set_AMEVCNTR1_EL0_Type_ACNT (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_AMEVCNTR1_EL0_Type_ACNT r v)


noncomputable def _set_AMEVCNTR0_EL0_Type_ACNT (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_AMEVCNTR0_EL0_Type_ACNT r v)


noncomputable def _set_AMEVCNTR0_Type_ACNT (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_AMEVCNTR0_Type_ACNT r v)


noncomputable def _set_AMEVCNTR1_Type_ACNT (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_AMEVCNTR1_Type_ACNT r v)


noncomputable def _set_AMCR_EL0_Type_CG1RZ (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_AMCR_EL0_Type_CG1RZ r v)


noncomputable def _set_AMCR_Type_CG1RZ (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_AMCR_Type_CG1RZ r v)


noncomputable def _set_AMCFGR_EL0_Type_NCG (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 64) )
  writeRegRef r_ref (_update_AMCFGR_EL0_Type_NCG r v)


end ArmFull.Functions
