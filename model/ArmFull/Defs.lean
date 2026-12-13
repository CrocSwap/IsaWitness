module public import ArmFull.DefsP.G_0
public import ArmFull.DefsP.G_1
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.G_3 set_option backward.proofsInPublic true @[expose] public section
open PreSail

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ConcurrencyInterfaceV1

namespace ArmFull

variable {real : Type} [Sail.SailReal real]
open option signal exception Feature ArchVersion Signal SecurityState PrivilegeLevel InstrSet DSBAlias WFxType ExceptionalOccurrenceTargetState PARTIDspaceType AccessType MemOp VARange MemAtomicOp CacheOp CacheOpScope CacheType CachePASpace MemType DeviceType Shareability MemTagType PASpace GPCF Fault ErrorState MBReqDomain MBReqTypes PrefetchHint Unpredictable Constraint RestrictType FPExc FPRounding FPType BranchType InterruptID Exception TranslationStage ATAccess Regime TGx DescriptorType SDFType SVECmp SMEExceptionType GCSInstruction MOPSStage TMFailure PGSe TimeStamp OpType CountOp ExtendType FPMaxMinOp FPUnaryOp FPConvOp MoveWideOp ShiftType LogicalOp SystemHintOp PSTATEField TLBILevel TLBIOp TLBIMemAttr VBitOp CompareOp ImmediateOp ReduceOp CrossTriggerIn __InstrEnc SRType VCGEType VFPNegMul VCGTtype VBitOps arm_acc_type BarrierExt Barrier
open Register

def pa_bits (bv : (BitVec 56)) : (BitVec 64) :=
  (Sail.BitVec.zeroExtend bv 64)

instance : Arch where
  va_size := 64
  pa := (BitVec 56)
  abort := Fault
  translation := (Option TranslationInfo)
  trans_start := TranslationStartInfo
  trans_end := AddressDescriptor
  fault := (Option FaultRecord)
  tlb_op := TLBIInfo
  cache_op := CacheRecord
  barrier := Barrier
  arch_ak := arm_acc_type
  sys_reg_id := Unit



abbrev SailM := PreSailM Regs oracleChoiceSource exception
abbrev SailME := PreSailME Regs oracleChoiceSource exception



instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs BranchType) where
  default := Register.Branchtypetaken
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs OpType) where
  default := Register.SPESampleOpType
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs ProcState) where
  default := Register.PSTATE
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs Signal) where
  default := Register.CP15SDISABLE
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs TMState) where
  default := Register.TSTATE
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs __InstrEnc) where
  default := Register.__ThisInstrEnc
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 1)) where
  default := Register.EventRegister
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 128)) where
  default := Register._TTBR0_EL1
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 16)) where
  default := Register.SPESampleDataSource
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 2)) where
  default := Register.BTypeNext
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 24)) where
  default := Register.__SPE_LFSR
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 256)) where
  default := Register._FFR
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 3)) where
  default := Register.__mpam_vpmr_max
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32)) where
  default := Register.__trcclaim_tags
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 4)) where
  default := Register.__currentCond
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 512)) where
  default := Register._ZT0
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 56)) where
  default := Register.__CNTReadBase
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64)) where
  default := Register.R0
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 8)) where
  default := Register.SPESampleSubclass
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 88)) where
  default := Register.PhysicalCount
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs Bool) where
  default := Register.FEAT_AA32EL0_IMPLEMENTED
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs Int) where
  default := Register.SEE
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Option InterruptID)) where
  default := Register.__GIC_Active
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Option (BitVec 32))) where
  default := Register.__emulator_termination_opcode
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 256) 16)) where
  default := Register._P
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 32) 16)) where
  default := Register._DBGBCR
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 16)) where
  default := Register.ICH_LR_EL2
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector Bool 16)) where
  default := Register.VariantImplemented
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 2048) 256)) where
  default := Register._ZA
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector Bool 259)) where
  default := Register.FeatureImpl
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 32) 31)) where
  default := Register._PMEVTYPER
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 31)) where
  default := Register.PMEVCNTSVR_EL1
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector Bool 31)) where
  default := Register.PMULastThresholdValue
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector Int 31)) where
  default := Register.PMUEventAccumulator
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 2048) 32)) where
  default := Register._Z
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 32)) where
  default := Register._Dclone
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector Bool 32)) where
  default := Register.SPESampleAddressValid
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector Int 32)) where
  default := Register.SPESampleCounter
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 32) 4)) where
  default := Register._ICV_AP0R
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 4)) where
  default := Register.ERRnFR
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 5)) where
  default := Register.RC
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 64)) where
  default := Register.Records_INF
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 8) 64)) where
  default := Register.SPERecordData
instance : Inhabited (Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 7)) where
  default := Register.__ICACHE_CCSIDR_RESET
