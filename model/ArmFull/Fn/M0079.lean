module public import Sail
public import ArmFull.Defs
public import ArmFull.SpecializationV1
public import ArmFull.AbstractReal
public import ArmFull.ArmExtrasFork set_option backward.proofsInPublic true @[expose] public section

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

noncomputable def _update_PMCEID1_EL0_Type_IDhi20 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 52 52 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi20 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 52 52 x)


noncomputable def _update_PMCEID2_Type_IDhi20 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 20 20 x)


noncomputable def _update_PMCEID3_Type_IDhi20 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 20 20 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi20 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 52 52)


noncomputable def _get_PMCEID2_Type_IDhi20 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)


noncomputable def _get_PMCEID3_Type_IDhi20 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)


noncomputable def _get_PMCEID1_EL0_Type_IDhi21 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 53 53)


noncomputable def _update_PMCEID1_EL0_Type_IDhi21 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 53 53 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi21 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 53 53 x)


noncomputable def _update_PMCEID2_Type_IDhi21 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 21 21 x)


noncomputable def _update_PMCEID3_Type_IDhi21 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 21 21 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi21 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 53 53)


noncomputable def _get_PMCEID2_Type_IDhi21 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)


noncomputable def _get_PMCEID3_Type_IDhi21 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)


noncomputable def _get_PMCEID1_EL0_Type_IDhi22 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 54 54)


noncomputable def _update_PMCEID1_EL0_Type_IDhi22 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 54 54 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi22 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 54 54 x)


noncomputable def _update_PMCEID2_Type_IDhi22 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 22 22 x)


noncomputable def _update_PMCEID3_Type_IDhi22 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 22 22 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi22 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 54 54)


noncomputable def _get_PMCEID2_Type_IDhi22 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)


noncomputable def _get_PMCEID3_Type_IDhi22 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)


noncomputable def _get_PMCEID1_EL0_Type_IDhi23 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 55 55)


noncomputable def _update_PMCEID1_EL0_Type_IDhi23 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 55 55 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi23 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 55 55 x)


noncomputable def _update_PMCEID2_Type_IDhi23 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 23 23 x)


noncomputable def _update_PMCEID3_Type_IDhi23 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 23 23 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi23 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 55 55)


noncomputable def _get_PMCEID2_Type_IDhi23 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)


noncomputable def _get_PMCEID3_Type_IDhi23 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)


noncomputable def _get_PMCEID1_EL0_Type_IDhi24 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 56 56)


noncomputable def _update_PMCEID1_EL0_Type_IDhi24 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 56 56 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi24 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 56 56 x)


noncomputable def _update_PMCEID2_Type_IDhi24 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 24 24 x)


noncomputable def _update_PMCEID3_Type_IDhi24 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 24 24 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi24 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 56 56)


noncomputable def _get_PMCEID2_Type_IDhi24 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)


noncomputable def _get_PMCEID3_Type_IDhi24 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)


noncomputable def _get_PMCEID1_EL0_Type_IDhi25 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 57 57)


noncomputable def _update_PMCEID1_EL0_Type_IDhi25 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 57 57 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi25 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 57 57 x)


noncomputable def _update_PMCEID2_Type_IDhi25 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 25 25 x)


noncomputable def _update_PMCEID3_Type_IDhi25 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 25 25 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi25 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 57 57)


noncomputable def _get_PMCEID2_Type_IDhi25 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)


noncomputable def _get_PMCEID3_Type_IDhi25 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)


noncomputable def _get_PMCEID1_EL0_Type_IDhi26 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 58 58)


noncomputable def _update_PMCEID1_EL0_Type_IDhi26 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 58 58 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi26 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 58 58 x)


noncomputable def _update_PMCEID2_Type_IDhi26 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 26 26 x)


noncomputable def _update_PMCEID3_Type_IDhi26 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 26 26 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi26 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 58 58)


noncomputable def _get_PMCEID2_Type_IDhi26 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 26 26)


noncomputable def _get_PMCEID3_Type_IDhi26 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 26 26)


noncomputable def _get_PMCEID1_EL0_Type_IDhi27 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 59 59)


noncomputable def _update_PMCEID1_EL0_Type_IDhi27 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 59 59 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi27 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 59 59 x)


noncomputable def _update_PMCEID2_Type_IDhi27 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 27 27 x)


noncomputable def _update_PMCEID3_Type_IDhi27 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 27 27 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi27 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 59 59)


noncomputable def _get_PMCEID2_Type_IDhi27 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 27 27)


noncomputable def _get_PMCEID3_Type_IDhi27 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 27 27)


noncomputable def _get_PMCEID1_EL0_Type_IDhi28 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 60 60)


noncomputable def _update_PMCEID1_EL0_Type_IDhi28 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 60 60 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi28 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 60 60 x)


noncomputable def _update_PMCEID2_Type_IDhi28 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 28 28 x)


noncomputable def _update_PMCEID3_Type_IDhi28 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 28 28 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi28 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 60 60)


noncomputable def _get_PMCEID2_Type_IDhi28 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 28 28)


noncomputable def _get_PMCEID3_Type_IDhi28 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 28 28)


noncomputable def _get_PMCEID1_EL0_Type_IDhi29 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 61 61)


noncomputable def _update_PMCEID1_EL0_Type_IDhi29 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 61 61 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi29 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 61 61 x)


noncomputable def _update_PMCEID2_Type_IDhi29 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 29 29 x)


noncomputable def _update_PMCEID3_Type_IDhi29 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 29 29 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi29 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 61 61)


noncomputable def _get_PMCEID2_Type_IDhi29 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)


noncomputable def _get_PMCEID3_Type_IDhi29 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)


noncomputable def _get_PMCEID1_EL0_Type_IDhi3 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 35 35)


noncomputable def _update_PMCEID1_EL0_Type_IDhi3 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 35 35 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi3 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 35 35 x)


noncomputable def _update_PMCEID2_Type_IDhi3 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _update_PMCEID3_Type_IDhi3 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi3 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 35 35)


noncomputable def _get_PMCEID2_Type_IDhi3 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _get_PMCEID3_Type_IDhi3 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _get_PMCEID1_EL0_Type_IDhi30 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 62 62)


noncomputable def _update_PMCEID1_EL0_Type_IDhi30 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 62 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi30 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 62 x)


noncomputable def _update_PMCEID2_Type_IDhi30 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 30 30 x)


noncomputable def _update_PMCEID3_Type_IDhi30 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 30 30 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi30 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 62 62)


noncomputable def _get_PMCEID2_Type_IDhi30 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 30 30)


noncomputable def _get_PMCEID3_Type_IDhi30 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 30 30)


noncomputable def _get_PMCEID1_EL0_Type_IDhi31 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)


noncomputable def _update_PMCEID1_EL0_Type_IDhi31 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi31 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)


noncomputable def _update_PMCEID2_Type_IDhi31 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 31 x)


noncomputable def _update_PMCEID3_Type_IDhi31 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 31 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi31 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)


noncomputable def _get_PMCEID2_Type_IDhi31 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)


noncomputable def _get_PMCEID3_Type_IDhi31 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)


noncomputable def _get_PMCEID1_EL0_Type_IDhi4 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 36 36)


noncomputable def _update_PMCEID1_EL0_Type_IDhi4 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 36 36 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi4 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 36 36 x)


noncomputable def _update_PMCEID2_Type_IDhi4 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 4 4 x)


noncomputable def _update_PMCEID3_Type_IDhi4 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 4 4 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi4 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 36 36)


noncomputable def _get_PMCEID2_Type_IDhi4 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)


noncomputable def _get_PMCEID3_Type_IDhi4 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)


noncomputable def _get_PMCEID1_EL0_Type_IDhi5 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 37 37)


noncomputable def _update_PMCEID1_EL0_Type_IDhi5 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 37 37 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi5 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 37 37 x)


noncomputable def _update_PMCEID2_Type_IDhi5 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 5 5 x)


noncomputable def _update_PMCEID3_Type_IDhi5 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 5 5 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi5 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 37 37)


noncomputable def _get_PMCEID2_Type_IDhi5 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)


noncomputable def _get_PMCEID3_Type_IDhi5 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)


noncomputable def _get_PMCEID1_EL0_Type_IDhi6 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 38 38)


noncomputable def _update_PMCEID1_EL0_Type_IDhi6 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 38 38 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi6 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 38 38 x)


noncomputable def _update_PMCEID2_Type_IDhi6 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 6 6 x)


noncomputable def _update_PMCEID3_Type_IDhi6 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 6 6 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi6 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 38 38)


noncomputable def _get_PMCEID2_Type_IDhi6 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)


noncomputable def _get_PMCEID3_Type_IDhi6 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)


noncomputable def _get_PMCEID1_EL0_Type_IDhi7 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 39 39)


noncomputable def _update_PMCEID1_EL0_Type_IDhi7 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 39 39 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi7 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 39 39 x)


noncomputable def _update_PMCEID2_Type_IDhi7 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 7 7 x)


noncomputable def _update_PMCEID3_Type_IDhi7 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 7 7 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi7 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 39 39)


noncomputable def _get_PMCEID2_Type_IDhi7 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)


noncomputable def _get_PMCEID3_Type_IDhi7 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)


noncomputable def _get_PMCEID1_EL0_Type_IDhi8 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 40 40)


noncomputable def _update_PMCEID1_EL0_Type_IDhi8 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 40 40 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi8 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 40 40 x)


noncomputable def _update_PMCEID2_Type_IDhi8 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _update_PMCEID3_Type_IDhi8 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi8 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 40 40)


noncomputable def _get_PMCEID2_Type_IDhi8 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _get_PMCEID3_Type_IDhi8 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _get_PMCEID1_EL0_Type_IDhi9 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 41 41)


noncomputable def _update_PMCEID1_EL0_Type_IDhi9 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 41 41 x)


noncomputable def _update_PMCEID0_EL0_Type_IDhi9 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 41 41 x)


noncomputable def _update_PMCEID2_Type_IDhi9 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _update_PMCEID3_Type_IDhi9 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _get_PMCEID0_EL0_Type_IDhi9 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 41 41)


noncomputable def _get_PMCEID2_Type_IDhi9 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def _get_PMCEID3_Type_IDhi9 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def Mk_CNTPS_TVAL_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def undefined_ICV_AP1R_EL1_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_ICV_AP1R_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_LOREA_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_CNTV_TVAL_EL0_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_ICV_DIR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_ICC_IAR1_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_MPIDR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_DBGCLAIMCLR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_ICV_HPPIR1_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_ID_PFR2_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def undefined_SPMACCESSR_EL3_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_SPMACCESSR_EL3_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def __set_CNTHV_CTL_EL2 (value_name : (BitVec 64)) : SailM Unit := do
  let r : CNTHV_CTL_EL2_Type := value_name
  let w__0 ← (( do readReg CNTHV_CTL_EL2 ) : SailM (BitVec 64) )
  writeReg CNTHV_CTL_EL2 (Sail.BitVec.updateSubrange w__0 1 0 (BitVec.slice r 0 2))
  let w__1 ← (( do readReg CNTHV_CTL_EL2 ) : SailM (BitVec 64) )
  writeReg CNTHV_CTL_EL2 (Sail.BitVec.updateSubrange w__1 63 3 (BitVec.slice r 3 61))


noncomputable def Mk_ICC_EOIR0_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_ID_AA64ZFR0_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_ID_AA64ZFR0_EL1_Type_B16B16 (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 27 24)


noncomputable def _update_ID_AA64ZFR0_EL1_Type_B16B16 (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 27 24 x)


noncomputable def _update_ID_AA64SMFR0_EL1_Type_B16B16 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 43 43 x)


noncomputable def _get_ID_AA64SMFR0_EL1_Type_B16B16 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 43 43)


noncomputable def _get_ID_AA64ZFR0_EL1_Type_BitPerm (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 19 16)


noncomputable def _update_ID_AA64ZFR0_EL1_Type_BitPerm (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 19 16 x)


noncomputable def _get_ID_AA64ZFR0_EL1_Type_F32MM (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 55 52)


noncomputable def _update_ID_AA64ZFR0_EL1_Type_F32MM (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 55 52 x)


noncomputable def _get_ID_AA64ZFR0_EL1_Type_F64MM (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 59 56)


noncomputable def _update_ID_AA64ZFR0_EL1_Type_F64MM (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 59 56 x)


noncomputable def _get_ID_AA64ZFR0_EL1_Type_SVEver (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)


noncomputable def _update_ID_AA64ZFR0_EL1_Type_SVEver (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 0 x)


noncomputable def CNTVOFF_read (_ : Unit) : SailM (BitVec 64) := do
  let r ← (( do readReg _CNTVOFF ) : SailM CNTVOFF_Type )
  let w__0 ← (( do readReg CNTVOFF_EL2 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 63 0 (BitVec.slice w__0 0 64)) : (BitVec 64))
  (pure (r))


noncomputable def CNTVOFF_write (value_name : (BitVec 64)) : SailM Unit := do
  let r : CNTVOFF_Type := value_name
  let w__0 ← (( do readReg CNTVOFF_EL2 ) : SailM (BitVec 64) )
  writeReg CNTVOFF_EL2 (Sail.BitVec.updateSubrange w__0 63 0 (BitVec.slice r 0 64))
  writeReg _CNTVOFF r


noncomputable def CNTHP_CVAL_write (value_name : (BitVec 64)) : SailM Unit := do
  let r : CNTHP_CVAL_Type := value_name
  let w__0 ← (( do readReg CNTHP_CVAL_EL2 ) : SailM (BitVec 64) )
  writeReg CNTHP_CVAL_EL2 (Sail.BitVec.updateSubrange w__0 63 0 (BitVec.slice r 0 64))
  writeReg _CNTHP_CVAL r


noncomputable def undefined_CNTV_CVAL_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_CNTV_CVAL_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def CNTV_CVAL_read (_ : Unit) : SailM (BitVec 64) := do
  let r ← (( do readReg _CNTV_CVAL ) : SailM CNTV_CVAL_Type )
  let w__0 ← (( do readReg CNTV_CVAL_EL0 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 63 0 (BitVec.slice w__0 0 64)) : (BitVec 64))
  (pure (r))


noncomputable def CNTV_CVAL_write (value_name : (BitVec 64)) : SailM Unit := do
  let r : CNTV_CVAL_Type := value_name
  let w__0 ← (( do readReg CNTV_CVAL_EL0 ) : SailM (BitVec 64) )
  writeReg CNTV_CVAL_EL0 (Sail.BitVec.updateSubrange w__0 63 0 (BitVec.slice r 0 64))
  writeReg _CNTV_CVAL r


noncomputable def CNTP_CVAL_NS_write (value_name : (BitVec 64)) : SailM Unit := do
  let r : CNTP_CVAL_Type := value_name
  let w__0 ← (( do readReg CNTP_CVAL_EL0 ) : SailM (BitVec 64) )
  writeReg CNTP_CVAL_EL0 (Sail.BitVec.updateSubrange w__0 63 0 (BitVec.slice r 0 64))
  writeReg _CNTP_CVAL_NS r


noncomputable def Mk_ID_AA64SMFR0_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_ID_AA64SMFR0_EL1_Type_B16F32 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 34 34)


noncomputable def _update_ID_AA64SMFR0_EL1_Type_B16F32 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 34 34 x)


noncomputable def _get_ID_AA64SMFR0_EL1_Type_BI32I32 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 33 33)


noncomputable def _update_ID_AA64SMFR0_EL1_Type_BI32I32 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 33 33 x)


noncomputable def _get_ID_AA64SMFR0_EL1_Type_F16F16 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 42 42)


end ArmFull.Functions
