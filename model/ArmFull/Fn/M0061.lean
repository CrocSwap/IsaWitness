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

noncomputable def _get_PMSEVFR_EL1_Type_E21 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)


noncomputable def _update_PMSEVFR_EL1_Type_E21 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 21 21 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E21 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 21 21 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E21 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)


noncomputable def _get_PMSEVFR_EL1_Type_E22 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)


noncomputable def _update_PMSEVFR_EL1_Type_E22 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E22 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E22 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)


noncomputable def _get_PMSEVFR_EL1_Type_E23 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)


noncomputable def _update_PMSEVFR_EL1_Type_E23 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 23 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E23 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 23 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E23 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)


noncomputable def _get_PMSEVFR_EL1_Type_E24 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)


noncomputable def _update_PMSEVFR_EL1_Type_E24 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 24 24 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E24 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 24 24 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E24 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)


noncomputable def _get_PMSEVFR_EL1_Type_E25 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)


noncomputable def _update_PMSEVFR_EL1_Type_E25 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 25 25 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E25 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 25 25 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E25 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)


noncomputable def _get_PMSEVFR_EL1_Type_E26 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 26 26)


noncomputable def _update_PMSEVFR_EL1_Type_E26 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 26 26 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E26 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 26 26 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E26 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 26 26)


noncomputable def _get_PMSEVFR_EL1_Type_E27 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 27 27)


noncomputable def _update_PMSEVFR_EL1_Type_E27 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 27 27 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E27 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 27 27 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E27 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 27 27)


noncomputable def _get_PMSEVFR_EL1_Type_E28 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 28 28)


noncomputable def _update_PMSEVFR_EL1_Type_E28 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 28 28 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E28 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 28 28 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E28 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 28 28)


noncomputable def _get_PMSEVFR_EL1_Type_E29 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)


noncomputable def _update_PMSEVFR_EL1_Type_E29 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 29 29 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E29 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 29 29 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E29 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)


noncomputable def _get_PMSEVFR_EL1_Type_E3 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _update_PMSEVFR_EL1_Type_E3 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _update_EDVIDSR_Type_E3 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 29 29 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E3 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _get_EDVIDSR_Type_E3 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)


noncomputable def _get_PMSNEVFR_EL1_Type_E3 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _get_PMSEVFR_EL1_Type_E30 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 30 30)


noncomputable def _update_PMSEVFR_EL1_Type_E30 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 30 30 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E30 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 30 30 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E30 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 30 30)


noncomputable def _get_PMSEVFR_EL1_Type_E31 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)


noncomputable def _update_PMSEVFR_EL1_Type_E31 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 31 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E31 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 31 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E31 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)


noncomputable def _get_PMSEVFR_EL1_Type_E4 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)


noncomputable def _update_PMSEVFR_EL1_Type_E4 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E4 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E4 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)


noncomputable def _get_PMSEVFR_EL1_Type_E48 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 48 48)


noncomputable def _update_PMSEVFR_EL1_Type_E48 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 48 48 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E48 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 48 48 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E48 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 48 48)


noncomputable def _get_PMSEVFR_EL1_Type_E49 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 49 49)


noncomputable def _update_PMSEVFR_EL1_Type_E49 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 49 49 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E49 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 49 49 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E49 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 49 49)


noncomputable def _get_PMSEVFR_EL1_Type_E5 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)


noncomputable def _update_PMSEVFR_EL1_Type_E5 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E5 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E5 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)


noncomputable def _get_PMSEVFR_EL1_Type_E50 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 50 50)


noncomputable def _update_PMSEVFR_EL1_Type_E50 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 50 50 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E50 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 50 50 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E50 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 50 50)


noncomputable def _get_PMSEVFR_EL1_Type_E51 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 51 51)


noncomputable def _update_PMSEVFR_EL1_Type_E51 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 51 51 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E51 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 51 51 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E51 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 51 51)


noncomputable def _get_PMSEVFR_EL1_Type_E52 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 52 52)


noncomputable def _update_PMSEVFR_EL1_Type_E52 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 52 52 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E52 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 52 52 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E52 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 52 52)


noncomputable def _get_PMSEVFR_EL1_Type_E53 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 53 53)


noncomputable def _update_PMSEVFR_EL1_Type_E53 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 53 53 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E53 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 53 53 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E53 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 53 53)


noncomputable def _get_PMSEVFR_EL1_Type_E54 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 54 54)


noncomputable def _update_PMSEVFR_EL1_Type_E54 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 54 54 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E54 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 54 54 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E54 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 54 54)


noncomputable def _get_PMSEVFR_EL1_Type_E55 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 55 55)


noncomputable def _update_PMSEVFR_EL1_Type_E55 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 55 55 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E55 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 55 55 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E55 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 55 55)


noncomputable def _get_PMSEVFR_EL1_Type_E56 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 56 56)


noncomputable def _update_PMSEVFR_EL1_Type_E56 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 56 56 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E56 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 56 56 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E56 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 56 56)


noncomputable def _get_PMSEVFR_EL1_Type_E57 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 57 57)


noncomputable def _update_PMSEVFR_EL1_Type_E57 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 57 57 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E57 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 57 57 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E57 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 57 57)


noncomputable def _get_PMSEVFR_EL1_Type_E58 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 58 58)


noncomputable def _update_PMSEVFR_EL1_Type_E58 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 58 58 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E58 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 58 58 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E58 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 58 58)


noncomputable def _get_PMSEVFR_EL1_Type_E59 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 59 59)


noncomputable def _update_PMSEVFR_EL1_Type_E59 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 59 59 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E59 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 59 59 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E59 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 59 59)


noncomputable def _get_PMSEVFR_EL1_Type_E6 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)


noncomputable def _update_PMSEVFR_EL1_Type_E6 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E6 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E6 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)


noncomputable def _get_PMSEVFR_EL1_Type_E60 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 60 60)


noncomputable def _update_PMSEVFR_EL1_Type_E60 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 60 60 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E60 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 60 60 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E60 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 60 60)


noncomputable def _get_PMSEVFR_EL1_Type_E61 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 61 61)


noncomputable def _update_PMSEVFR_EL1_Type_E61 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 61 61 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E61 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 61 61 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E61 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 61 61)


noncomputable def _get_PMSEVFR_EL1_Type_E62 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 62 62)


noncomputable def _update_PMSEVFR_EL1_Type_E62 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 62 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E62 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 62 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E62 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 62 62)


noncomputable def _get_PMSEVFR_EL1_Type_E63 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)


noncomputable def _update_PMSEVFR_EL1_Type_E63 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E63 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E63 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)


noncomputable def _get_PMSEVFR_EL1_Type_E7 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)


noncomputable def _update_PMSEVFR_EL1_Type_E7 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E7 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E7 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)


noncomputable def _get_PMSEVFR_EL1_Type_E8 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _update_PMSEVFR_EL1_Type_E8 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E8 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E8 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _get_PMSEVFR_EL1_Type_E9 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def _update_PMSEVFR_EL1_Type_E9 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _update_PMSNEVFR_EL1_Type_E9 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _get_PMSNEVFR_EL1_Type_E9 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def Mk_PMSFCR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_PMSFCR_EL1_Type_B (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 16 16)


noncomputable def _update_PMSFCR_EL1_Type_B (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 16 16 x)


noncomputable def _get_PMSFCR_EL1_Type_LD (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)


noncomputable def _update_PMSFCR_EL1_Type_LD (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 17 17 x)


noncomputable def _update_LORID_EL1_Type_LD (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 16 x)


noncomputable def _get_LORID_EL1_Type_LD (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 23 16)


noncomputable def Mk_PMSLATFR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_PMSLATFR_EL1_Type_MINLAT (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)


noncomputable def _update_PMSLATFR_EL1_Type_MINLAT (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 0 x)


noncomputable def Mk_PMSNEVFR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_PMBIDR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_PMBIDR_EL1_Type_Align (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)


noncomputable def _update_PMBIDR_EL1_Type_Align (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 0 x)


/-- Type quantifiers: k_is_load : Bool -/
noncomputable def SPESampleExtendedLoadStore (ar : (BitVec 1)) (excl : (BitVec 1)) (at' : (BitVec 1)) (is_load : Bool) : SailM Unit := do
  writeReg SPESampleClass 0b01#2
  let ldst : (BitVec 1) :=
    if (is_load : Bool)
    then 0#1
    else 1#1
  writeReg SPESampleSubclass (((((0b000#3 +++ ar) +++ excl) +++ at') +++ 1#1) +++ ldst)
  writeReg SPESampleSubclassValid true
  if (is_load : Bool)
  then
    (do
      if ((at' == 1#1) : Bool)
      then
        (do
          writeReg SPESampleOpType OpType_LoadAtomic)
      else
        (do
          writeReg SPESampleOpType OpType_Load))
  else
    (do
      writeReg SPESampleOpType OpType_Store)


noncomputable def SPESampleSIMDFPLoadStore (_ : Unit) : SailM Unit := do
  writeReg SPESampleClass 0b01#2
  let w__0 ← (( do readReg SPESampleSubclass ) : SailM (BitVec 8) )
  writeReg SPESampleSubclass (Sail.BitVec.updateSubrange w__0 7 1 0b0000010#7)
  writeReg SPESampleSubclassValid true


noncomputable def SPESampleMemSet (_ : Unit) : SailM Unit := do
  writeReg SPESampleClass 0b01#2
  let w__0 ← (( do readReg SPESampleSubclass ) : SailM (BitVec 8) )
  writeReg SPESampleSubclass (Sail.BitVec.updateSubrange w__0 7 0 0b00100101#8)
  writeReg SPESampleSubclassValid true
  writeReg SPESampleOpType OpType_Store


noncomputable def Mk_BRBINFINJ_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def undefined_BRBSRCINJ_EL1_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_BRBSRCINJ_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def undefined_BRBTGTINJ_EL1_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_BRBTGTINJ_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


/-- Type quantifiers: k_stream : Bool, target : Int -/
noncomputable def Hint_Prefetch (address : (BitVec 64)) (hint : PrefetchHint) (target : Int) (stream : Bool) : Unit :=
  ()


noncomputable def report_tlbi (r : TLBIRecord) (s : Shareability) : SailM Unit := do
  (sail_tlbi
    { rec' := r
      shareability := s })


noncomputable def Broadcast (shareability : Shareability) (r : TLBIRecord) : Unit :=
  ()


noncomputable def CACHE_OP (r : CacheRecord) : SailM Unit := do
  (sail_cache_op r)


noncomputable def Mk_DCZID_EL0_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_DCZID_EL0_Type_BS (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)


noncomputable def _update_DCZID_EL0_Type_BS (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 0 x)


noncomputable def _update_GMID_EL1_Type_BS (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 0 x)


noncomputable def _get_GMID_EL1_Type_BS (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)


noncomputable def _get_DCZID_EL0_Type_DZP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)


noncomputable def _update_DCZID_EL0_Type_DZP (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)


noncomputable def AArch32_S1IASize (txsz : (BitVec 3)) : Int :=
  (32 -i (BitVec.toNat txsz))


noncomputable def undefined_MAIR0_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector_at (ℓ.child 0) 32)


noncomputable def Mk_MAIR0_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_PRRR_Type_DS0 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 16 16)


noncomputable def _get_PRRR_Type_DS1 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)


noncomputable def _get_PRRR_Type_NOS0 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)


noncomputable def _update_PRRR_Type_NOS0 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 24 24 x)


noncomputable def _get_PRRR_Type_NOS1 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)


noncomputable def _update_PRRR_Type_NOS1 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 25 25 x)


noncomputable def _get_PRRR_Type_NOS2 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 26 26)


noncomputable def _update_PRRR_Type_NOS2 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 26 26 x)


noncomputable def _get_PRRR_Type_NOS3 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 27 27)


noncomputable def _update_PRRR_Type_NOS3 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 27 27 x)


noncomputable def _get_PRRR_Type_NOS4 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 28 28)


noncomputable def _update_PRRR_Type_NOS4 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 28 28 x)


noncomputable def _get_PRRR_Type_NOS5 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)


noncomputable def _update_PRRR_Type_NOS5 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 29 29 x)


noncomputable def _get_PRRR_Type_NOS6 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 30 30)


noncomputable def _update_PRRR_Type_NOS6 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 30 30 x)


end ArmFull.Functions
