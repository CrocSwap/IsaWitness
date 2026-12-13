module public import ArmFull.DefsP.T1 set_option backward.proofsInPublic true @[expose] public section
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
namespace Register
def __emulator_termination_opcode : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Option (BitVec 32)) where
  get r := r.__emulator_termination_opcode
  set v r := { r with __emulator_termination_opcode := v }
@[simp] theorem __emulator_termination_opcode_get (r : Regs) : __emulator_termination_opcode.get r = r.__emulator_termination_opcode := rfl
@[simp] theorem __emulator_termination_opcode_set (v : (Option (BitVec 32))) (r : Regs) : __emulator_termination_opcode.set v r = { r with __emulator_termination_opcode := v } := rfl
@[simp] theorem __emulator_termination_opcode_get_set_same (v : (Option (BitVec 32))) (r : Regs) : __emulator_termination_opcode.get (__emulator_termination_opcode.set v r) = v := rfl

def PMEVCNTSVR_EL1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 31) where
  get r := r.PMEVCNTSVR_EL1
  set v r := { r with PMEVCNTSVR_EL1 := v }
@[simp] theorem PMEVCNTSVR_EL1_get (r : Regs) : PMEVCNTSVR_EL1.get r = r.PMEVCNTSVR_EL1 := rfl
@[simp] theorem PMEVCNTSVR_EL1_set (v : (Vector (BitVec 64) 31)) (r : Regs) : PMEVCNTSVR_EL1.set v r = { r with PMEVCNTSVR_EL1 := v } := rfl
@[simp] theorem PMEVCNTSVR_EL1_get_set_same (v : (Vector (BitVec 64) 31)) (r : Regs) : PMEVCNTSVR_EL1.get (PMEVCNTSVR_EL1.set v r) = v := rfl

def SPESampleCounter : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector Int 32) where
  get r := r.SPESampleCounter
  set v r := { r with SPESampleCounter := v }
@[simp] theorem SPESampleCounter_get (r : Regs) : SPESampleCounter.get r = r.SPESampleCounter := rfl
@[simp] theorem SPESampleCounter_set (v : (Vector Int 32)) (r : Regs) : SPESampleCounter.set v r = { r with SPESampleCounter := v } := rfl
@[simp] theorem SPESampleCounter_get_set_same (v : (Vector Int 32)) (r : Regs) : SPESampleCounter.get (SPESampleCounter.set v r) = v := rfl

def SPERecordData : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 8) 64) where
  get r := r.SPERecordData
  set v r := { r with SPERecordData := v }
@[simp] theorem SPERecordData_get (r : Regs) : SPERecordData.get r = r.SPERecordData := rfl
@[simp] theorem SPERecordData_set (v : (Vector (BitVec 8) 64)) (r : Regs) : SPERecordData.set v r = { r with SPERecordData := v } := rfl
@[simp] theorem SPERecordData_get_set_same (v : (Vector (BitVec 8) 64)) (r : Regs) : SPERecordData.get (SPERecordData.set v r) = v := rfl

def SP_EL3 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) where
  get r := r.SP_EL3
  set v r := { r with SP_EL3 := v }
@[simp] theorem SP_EL3_get (r : Regs) : SP_EL3.get r = r.SP_EL3 := rfl
@[simp] theorem SP_EL3_set (v : (BitVec 64)) (r : Regs) : SP_EL3.set v r = { r with SP_EL3 := v } := rfl
@[simp] theorem SP_EL3_get_set_same (v : (BitVec 64)) (r : Regs) : SP_EL3.get (SP_EL3.set v r) = v := rfl

def SP_EL2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) where
  get r := r.SP_EL2
  set v r := { r with SP_EL2 := v }
@[simp] theorem SP_EL2_get (r : Regs) : SP_EL2.get r = r.SP_EL2 := rfl
@[simp] theorem SP_EL2_set (v : (BitVec 64)) (r : Regs) : SP_EL2.set v r = { r with SP_EL2 := v } := rfl
@[simp] theorem SP_EL2_get_set_same (v : (BitVec 64)) (r : Regs) : SP_EL2.get (SP_EL2.set v r) = v := rfl

def SP_EL1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) where
  get r := r.SP_EL1
  set v r := { r with SP_EL1 := v }
@[simp] theorem SP_EL1_get (r : Regs) : SP_EL1.get r = r.SP_EL1 := rfl
@[simp] theorem SP_EL1_set (v : (BitVec 64)) (r : Regs) : SP_EL1.set v r = { r with SP_EL1 := v } := rfl
@[simp] theorem SP_EL1_get_set_same (v : (BitVec 64)) (r : Regs) : SP_EL1.get (SP_EL1.set v r) = v := rfl

def SP_EL0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) where
  get r := r.SP_EL0
  set v r := { r with SP_EL0 := v }
@[simp] theorem SP_EL0_get (r : Regs) : SP_EL0.get r = r.SP_EL0 := rfl
@[simp] theorem SP_EL0_set (v : (BitVec 64)) (r : Regs) : SP_EL0.set v r = { r with SP_EL0 := v } := rfl
@[simp] theorem SP_EL0_get_set_same (v : (BitVec 64)) (r : Regs) : SP_EL0.get (SP_EL0.set v r) = v := rfl

def __mpam_vpmr_max : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 3) where
  get r := r.__mpam_vpmr_max
  set v r := { r with __mpam_vpmr_max := v }
@[simp] theorem __mpam_vpmr_max_get (r : Regs) : __mpam_vpmr_max.get r = r.__mpam_vpmr_max := rfl
@[simp] theorem __mpam_vpmr_max_set (v : (BitVec 3)) (r : Regs) : __mpam_vpmr_max.set v r = { r with __mpam_vpmr_max := v } := rfl
@[simp] theorem __mpam_vpmr_max_get_set_same (v : (BitVec 3)) (r : Regs) : __mpam_vpmr_max.get (__mpam_vpmr_max.set v r) = v := rfl

def __BranchTaken : Sail.ConcurrencyInterfaceV1.RegisterRef Regs Bool where
  get r := r.__BranchTaken
  set v r := { r with __BranchTaken := v }
@[simp] theorem __BranchTaken_get (r : Regs) : __BranchTaken.get r = r.__BranchTaken := rfl
@[simp] theorem __BranchTaken_set (v : Bool) (r : Regs) : __BranchTaken.set v r = { r with __BranchTaken := v } := rfl
@[simp] theorem __BranchTaken_get_set_same (v : Bool) (r : Regs) : __BranchTaken.get (__BranchTaken.set v r) = v := rfl

def Branchtypetaken : Sail.ConcurrencyInterfaceV1.RegisterRef Regs BranchType where
  get r := r.Branchtypetaken
  set v r := { r with Branchtypetaken := v }
@[simp] theorem Branchtypetaken_get (r : Regs) : Branchtypetaken.get r = r.Branchtypetaken := rfl
@[simp] theorem Branchtypetaken_set (v : BranchType) (r : Regs) : Branchtypetaken.set v r = { r with Branchtypetaken := v } := rfl
@[simp] theorem Branchtypetaken_get_set_same (v : BranchType) (r : Regs) : Branchtypetaken.get (Branchtypetaken.set v r) = v := rfl

def __ThisInstrEnc : Sail.ConcurrencyInterfaceV1.RegisterRef Regs __InstrEnc where
  get r := r.__ThisInstrEnc
  set v r := { r with __ThisInstrEnc := v }
@[simp] theorem __ThisInstrEnc_get (r : Regs) : __ThisInstrEnc.get r = r.__ThisInstrEnc := rfl
@[simp] theorem __ThisInstrEnc_set (v : __InstrEnc) (r : Regs) : __ThisInstrEnc.set v r = { r with __ThisInstrEnc := v } := rfl
@[simp] theorem __ThisInstrEnc_get_set_same (v : __InstrEnc) (r : Regs) : __ThisInstrEnc.get (__ThisInstrEnc.set v r) = v := rfl

def __SPE_LFSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 24) where
  get r := r.__SPE_LFSR
  set v r := { r with __SPE_LFSR := v }
@[simp] theorem __SPE_LFSR_get (r : Regs) : __SPE_LFSR.get r = r.__SPE_LFSR := rfl
@[simp] theorem __SPE_LFSR_set (v : (BitVec 24)) (r : Regs) : __SPE_LFSR.set v r = { r with __SPE_LFSR := v } := rfl
@[simp] theorem __SPE_LFSR_get_set_same (v : (BitVec 24)) (r : Regs) : __SPE_LFSR.get (__SPE_LFSR.set v r) = v := rfl

def SPESampleOpType : Sail.ConcurrencyInterfaceV1.RegisterRef Regs OpType where
  get r := r.SPESampleOpType
  set v r := { r with SPESampleOpType := v }
@[simp] theorem SPESampleOpType_get (r : Regs) : SPESampleOpType.get r = r.SPESampleOpType := rfl
@[simp] theorem SPESampleOpType_set (v : OpType) (r : Regs) : SPESampleOpType.set v r = { r with SPESampleOpType := v } := rfl
@[simp] theorem SPESampleOpType_get_set_same (v : OpType) (r : Regs) : SPESampleOpType.get (SPESampleOpType.set v r) = v := rfl

def TSTATE : Sail.ConcurrencyInterfaceV1.RegisterRef Regs TMState where
  get r := r.TSTATE
  set v r := { r with TSTATE := v }
@[simp] theorem TSTATE_get (r : Regs) : TSTATE.get r = r.TSTATE := rfl
@[simp] theorem TSTATE_set (v : TMState) (r : Regs) : TSTATE.set v r = { r with TSTATE := v } := rfl
@[simp] theorem TSTATE_get_set_same (v : TMState) (r : Regs) : TSTATE.get (TSTATE.set v r) = v := rfl

def FPSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) where
  get r := r.FPSR
  set v r := { r with FPSR := v }
@[simp] theorem FPSR_get (r : Regs) : FPSR.get r = r.FPSR := rfl
@[simp] theorem FPSR_set (v : (BitVec 64)) (r : Regs) : FPSR.set v r = { r with FPSR := v } := rfl
@[simp] theorem FPSR_get_set_same (v : (BitVec 64)) (r : Regs) : FPSR.get (FPSR.set v r) = v := rfl

def FPCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) where
  get r := r.FPCR
  set v r := { r with FPCR := v }
@[simp] theorem FPCR_get (r : Regs) : FPCR.get r = r.FPCR := rfl
@[simp] theorem FPCR_set (v : (BitVec 64)) (r : Regs) : FPCR.set v r = { r with FPCR := v } := rfl
@[simp] theorem FPCR_get_set_same (v : (BitVec 64)) (r : Regs) : FPCR.get (FPCR.set v r) = v := rfl

def _ZT0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 512) where
  get r := r._ZT0
  set v r := { r with _ZT0 := v }
@[simp] theorem _ZT0_get (r : Regs) : _ZT0.get r = r._ZT0 := rfl
@[simp] theorem _ZT0_set (v : (BitVec 512)) (r : Regs) : _ZT0.set v r = { r with _ZT0 := v } := rfl
@[simp] theorem _ZT0_get_set_same (v : (BitVec 512)) (r : Regs) : _ZT0.get (_ZT0.set v r) = v := rfl

def _ZA : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 2048) 256) where
  get r := r._ZA
  set v r := { r with _ZA := v }
@[simp] theorem _ZA_get (r : Regs) : _ZA.get r = r._ZA := rfl
@[simp] theorem _ZA_set (v : (Vector (BitVec 2048) 256)) (r : Regs) : _ZA.set v r = { r with _ZA := v } := rfl
@[simp] theorem _ZA_get_set_same (v : (Vector (BitVec 2048) 256)) (r : Regs) : _ZA.get (_ZA.set v r) = v := rfl

def _FFR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 256) where
  get r := r._FFR
  set v r := { r with _FFR := v }
@[simp] theorem _FFR_get (r : Regs) : _FFR.get r = r._FFR := rfl
@[simp] theorem _FFR_set (v : (BitVec 256)) (r : Regs) : _FFR.set v r = { r with _FFR := v } := rfl
@[simp] theorem _FFR_get_set_same (v : (BitVec 256)) (r : Regs) : _FFR.get (_FFR.set v r) = v := rfl

def _P : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 256) 16) where
  get r := r._P
  set v r := { r with _P := v }
@[simp] theorem _P_get (r : Regs) : _P.get r = r._P := rfl
@[simp] theorem _P_set (v : (Vector (BitVec 256) 16)) (r : Regs) : _P.set v r = { r with _P := v } := rfl
@[simp] theorem _P_get_set_same (v : (Vector (BitVec 256) 16)) (r : Regs) : _P.get (_P.set v r) = v := rfl

def _Z : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 2048) 32) where
  get r := r._Z
  set v r := { r with _Z := v }
@[simp] theorem _Z_get (r : Regs) : _Z.get r = r._Z := rfl
@[simp] theorem _Z_set (v : (Vector (BitVec 2048) 32)) (r : Regs) : _Z.set v r = { r with _Z := v } := rfl
@[simp] theorem _Z_get_set_same (v : (Vector (BitVec 2048) 32)) (r : Regs) : _Z.get (_Z.set v r) = v := rfl

def BTypeCompatible : Sail.ConcurrencyInterfaceV1.RegisterRef Regs Bool where
  get r := r.BTypeCompatible
  set v r := { r with BTypeCompatible := v }
@[simp] theorem BTypeCompatible_get (r : Regs) : BTypeCompatible.get r = r.BTypeCompatible := rfl
@[simp] theorem BTypeCompatible_set (v : Bool) (r : Regs) : BTypeCompatible.set v r = { r with BTypeCompatible := v } := rfl
@[simp] theorem BTypeCompatible_get_set_same (v : Bool) (r : Regs) : BTypeCompatible.get (BTypeCompatible.set v r) = v := rfl

def BTypeNext : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 2) where
  get r := r.BTypeNext
  set v r := { r with BTypeNext := v }
@[simp] theorem BTypeNext_get (r : Regs) : BTypeNext.get r = r.BTypeNext := rfl
@[simp] theorem BTypeNext_set (v : (BitVec 2)) (r : Regs) : BTypeNext.set v r = { r with BTypeNext := v } := rfl
@[simp] theorem BTypeNext_get_set_same (v : (BitVec 2)) (r : Regs) : BTypeNext.get (BTypeNext.set v r) = v := rfl

def RC : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 5) where
  get r := r.RC
  set v r := { r with RC := v }
@[simp] theorem RC_get (r : Regs) : RC.get r = r.RC := rfl
@[simp] theorem RC_set (v : (Vector (BitVec 64) 5)) (r : Regs) : RC.set v r = { r with RC := v } := rfl
@[simp] theorem RC_get_set_same (v : (Vector (BitVec 64) 5)) (r : Regs) : RC.get (RC.set v r) = v := rfl

def PhysicalCount : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 88) where
  get r := r.PhysicalCount
  set v r := { r with PhysicalCount := v }
@[simp] theorem PhysicalCount_get (r : Regs) : PhysicalCount.get r = r.PhysicalCount := rfl
@[simp] theorem PhysicalCount_set (v : (BitVec 88)) (r : Regs) : PhysicalCount.set v r = { r with PhysicalCount := v } := rfl
@[simp] theorem PhysicalCount_get_set_same (v : (BitVec 88)) (r : Regs) : PhysicalCount.get (PhysicalCount.set v r) = v := rfl

def _PC : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) where
  get r := r._PC
  set v r := { r with _PC := v }
@[simp] theorem _PC_get (r : Regs) : _PC.get r = r._PC := rfl
@[simp] theorem _PC_set (v : (BitVec 64)) (r : Regs) : _PC.set v r = { r with _PC := v } := rfl
@[simp] theorem _PC_get_set_same (v : (BitVec 64)) (r : Regs) : _PC.get (_PC.set v r) = v := rfl

def ShouldAdvanceSS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs Bool where
  get r := r.ShouldAdvanceSS
  set v r := { r with ShouldAdvanceSS := v }
@[simp] theorem ShouldAdvanceSS_get (r : Regs) : ShouldAdvanceSS.get r = r.ShouldAdvanceSS := rfl
@[simp] theorem ShouldAdvanceSS_set (v : Bool) (r : Regs) : ShouldAdvanceSS.set v r = { r with ShouldAdvanceSS := v } := rfl
@[simp] theorem ShouldAdvanceSS_get_set_same (v : Bool) (r : Regs) : ShouldAdvanceSS.get (ShouldAdvanceSS.set v r) = v := rfl

def ShouldAdvanceIT : Sail.ConcurrencyInterfaceV1.RegisterRef Regs Bool where
  get r := r.ShouldAdvanceIT
  set v r := { r with ShouldAdvanceIT := v }
@[simp] theorem ShouldAdvanceIT_get (r : Regs) : ShouldAdvanceIT.get r = r.ShouldAdvanceIT := rfl
@[simp] theorem ShouldAdvanceIT_set (v : Bool) (r : Regs) : ShouldAdvanceIT.set v r = { r with ShouldAdvanceIT := v } := rfl
@[simp] theorem ShouldAdvanceIT_get_set_same (v : Bool) (r : Regs) : ShouldAdvanceIT.get (ShouldAdvanceIT.set v r) = v := rfl

def PSTATE : Sail.ConcurrencyInterfaceV1.RegisterRef Regs ProcState where
  get r := r.PSTATE
  set v r := { r with PSTATE := v }
@[simp] theorem PSTATE_get (r : Regs) : PSTATE.get r = r.PSTATE := rfl
@[simp] theorem PSTATE_set (v : ProcState) (r : Regs) : PSTATE.set v r = { r with PSTATE := v } := rfl
@[simp] theorem PSTATE_get_set_same (v : ProcState) (r : Regs) : PSTATE.get (PSTATE.set v r) = v := rfl

def PMULastThresholdValue : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector Bool 31) where
  get r := r.PMULastThresholdValue
  set v r := { r with PMULastThresholdValue := v }
@[simp] theorem PMULastThresholdValue_get (r : Regs) : PMULastThresholdValue.get r = r.PMULastThresholdValue := rfl
@[simp] theorem PMULastThresholdValue_set (v : (Vector Bool 31)) (r : Regs) : PMULastThresholdValue.set v r = { r with PMULastThresholdValue := v } := rfl
@[simp] theorem PMULastThresholdValue_get_set_same (v : (Vector Bool 31)) (r : Regs) : PMULastThresholdValue.get (PMULastThresholdValue.set v r) = v := rfl

def PMUEventAccumulator : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector Int 31) where
  get r := r.PMUEventAccumulator
  set v r := { r with PMUEventAccumulator := v }
@[simp] theorem PMUEventAccumulator_get (r : Regs) : PMUEventAccumulator.get r = r.PMUEventAccumulator := rfl
@[simp] theorem PMUEventAccumulator_set (v : (Vector Int 31)) (r : Regs) : PMUEventAccumulator.set v r = { r with PMUEventAccumulator := v } := rfl
@[simp] theorem PMUEventAccumulator_get_set_same (v : (Vector Int 31)) (r : Regs) : PMUEventAccumulator.get (PMUEventAccumulator.set v r) = v := rfl

def VariantImplemented : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector Bool 16) where
  get r := r.VariantImplemented
  set v r := { r with VariantImplemented := v }
@[simp] theorem VariantImplemented_get (r : Regs) : VariantImplemented.get r = r.VariantImplemented := rfl
@[simp] theorem VariantImplemented_set (v : (Vector Bool 16)) (r : Regs) : VariantImplemented.set v r = { r with VariantImplemented := v } := rfl
@[simp] theorem VariantImplemented_get_set_same (v : (Vector Bool 16)) (r : Regs) : VariantImplemented.get (VariantImplemented.set v r) = v := rfl

def FeatureImpl : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector Bool 259) where
  get r := r.FeatureImpl
  set v r := { r with FeatureImpl := v }
@[simp] theorem FeatureImpl_get (r : Regs) : FeatureImpl.get r = r.FeatureImpl := rfl
@[simp] theorem FeatureImpl_set (v : (Vector Bool 259)) (r : Regs) : FeatureImpl.set v r = { r with FeatureImpl := v } := rfl
@[simp] theorem FeatureImpl_get_set_same (v : (Vector Bool 259)) (r : Regs) : FeatureImpl.get (FeatureImpl.set v r) = v := rfl

@[reducible] def R0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 0 (by decide)
@[reducible] def R1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 1 (by decide)
@[reducible] def R2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 2 (by decide)
@[reducible] def R3 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 3 (by decide)
@[reducible] def R4 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 4 (by decide)
@[reducible] def R5 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 5 (by decide)
@[reducible] def R6 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 6 (by decide)
@[reducible] def R7 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 7 (by decide)
@[reducible] def R8 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 8 (by decide)
@[reducible] def R9 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 9 (by decide)
@[reducible] def R10 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 10 (by decide)
@[reducible] def R11 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 11 (by decide)
@[reducible] def R12 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 12 (by decide)
@[reducible] def R13 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 13 (by decide)
@[reducible] def R14 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 14 (by decide)
@[reducible] def R15 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 15 (by decide)
@[reducible] def R16 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 16 (by decide)
@[reducible] def R17 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 17 (by decide)
@[reducible] def R18 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 18 (by decide)
@[reducible] def R19 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 19 (by decide)
@[reducible] def R20 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 20 (by decide)
@[reducible] def R21 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 21 (by decide)
@[reducible] def R22 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 22 (by decide)
@[reducible] def R23 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 23 (by decide)
@[reducible] def R24 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 24 (by decide)
@[reducible] def R25 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 25 (by decide)
@[reducible] def R26 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 26 (by decide)
@[reducible] def R27 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 27 (by decide)
@[reducible] def R28 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 28 (by decide)
@[reducible] def R29 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 29 (by decide)
@[reducible] def R30 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) := Regs.ref_gpr 30 (by decide)
@[reducible] def _HACTLR2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HACTLR2
@[reducible] def _ERXSTATUS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXSTATUS
@[reducible] def _ERXMISC3 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXMISC3
@[reducible] def _ERXMISC7 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXMISC7
@[reducible] def _ERXADDR2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXADDR2
@[reducible] def _ERXMISC4 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXMISC4
@[reducible] def _ERXMISC6 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXMISC6
@[reducible] def _ERXCTLR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXCTLR
@[reducible] def _ERXMISC1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXMISC1
@[reducible] def _ERXCTLR2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXCTLR2
@[reducible] def _ERXMISC5 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXMISC5
@[reducible] def _ERXMISC0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXMISC0
@[reducible] def _ERXADDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXADDR
@[reducible] def _ERXFR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXFR
@[reducible] def _ERXMISC2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXMISC2
@[reducible] def _ERXFR2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERXFR2
@[reducible] def _AMAIR1_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._AMAIR1_NS
@[reducible] def AMAIR1_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .AMAIR1_S
@[reducible] def _DBGDTRTXint : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._DBGDTRTXint
@[reducible] def _HTPIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HTPIDR
@[reducible] def _DBGDTRRXint : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._DBGDTRRXint
@[reducible] def _TPIDRPRW_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._TPIDRPRW_NS
@[reducible] def TPIDRPRW_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .TPIDRPRW_S
@[reducible] def _HAIFSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HAIFSR
@[reducible] def _HAMAIR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HAMAIR1
@[reducible] def _ACTLR2_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ACTLR2_NS
@[reducible] def ACTLR2_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .ACTLR2_S
@[reducible] def _DBGOSECCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._DBGOSECCR
@[reducible] def _PMINTENSET : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._PMINTENSET
@[reducible] def _CNTFRQ : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._CNTFRQ
@[reducible] def _HADFSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HADFSR
@[reducible] def _AIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._AIDR
@[reducible] def _HAMAIR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HAMAIR0
@[reducible] def _AMAIR0_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._AMAIR0_NS
@[reducible] def AMAIR0_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .AMAIR0_S
@[reducible] def _DBGDTRRXext : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._DBGDTRRXext
@[reducible] def DBGOSLAR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .DBGOSLAR
@[reducible] def _ACTLR_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ACTLR_NS
@[reducible] def ACTLR_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .ACTLR_S
@[reducible] def _DBGDTRTXext : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._DBGDTRTXext
@[reducible] def _TPIDRURO_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._TPIDRURO_NS
@[reducible] def TPIDRURO_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .TPIDRURO_S
@[reducible] def _REVIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._REVIDR
@[reducible] def _ADFSR_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ADFSR_NS
@[reducible] def ADFSR_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .ADFSR_S
@[reducible] def _TPIDRURW_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._TPIDRURW_NS
@[reducible] def TPIDRURW_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .TPIDRURW_S
@[reducible] def TCMTR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .TCMTR
@[reducible] def _HACTLR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HACTLR
@[reducible] def _HACR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HACR
@[reducible] def _AIFSR_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._AIFSR_NS
@[reducible] def AIFSR_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .AIFSR_S
@[reducible] def _PMOVSSET : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._PMOVSSET
@[reducible] def DACR_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .DACR_S
@[reducible] def _DACR_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._DACR_NS
@[reducible] def _HMAIR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HMAIR1
@[reducible] def _HMAIR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HMAIR0
@[reducible] def _MAIR1_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._MAIR1_S
@[reducible] def _MAIR1_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._MAIR1_NS
@[reducible] def _MAIR0_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._MAIR0_S
@[reducible] def _MAIR0_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._MAIR0_NS
@[reducible] def __CNTbase_frequency : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .__CNTbase_frequency
@[reducible] def GICD_TYPER : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICD_TYPER
@[reducible] def EDDEVARCH : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .EDDEVARCH
@[reducible] def CTIDEVARCH : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .CTIDEVARCH
@[reducible] def CNTFID0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .CNTFID0
@[reducible] def CFG_MPIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .CFG_MPIDR
@[reducible] def AMIIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .AMIIDR
@[reducible] def AMDEVARCH : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .AMDEVARCH
@[reducible] def _PMCEID3 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._PMCEID3
@[reducible] def _PMCEID2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._PMCEID2
@[reducible] def _PMCEID1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._PMCEID1
@[reducible] def _PMCEID0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._PMCEID0
@[reducible] def _NMRR_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._NMRR_NS
@[reducible] def NMRR_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .NMRR_S
@[reducible] def _MVFR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._MVFR1
@[reducible] def _MVFR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._MVFR0
@[reducible] def _MIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._MIDR
@[reducible] def _ID_PFR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_PFR1
@[reducible] def _ID_PFR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_PFR0
@[reducible] def _ID_MMFR4 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_MMFR4
@[reducible] def _ID_MMFR3 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_MMFR3
@[reducible] def _ID_MMFR2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_MMFR2
@[reducible] def _ID_MMFR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_MMFR1
@[reducible] def _ID_MMFR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_MMFR0
@[reducible] def _ID_ISAR6 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_ISAR6
@[reducible] def _ID_ISAR4 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_ISAR4
@[reducible] def _ID_ISAR3 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_ISAR3
@[reducible] def _ID_ISAR2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_ISAR2
@[reducible] def _ID_ISAR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_ISAR1
@[reducible] def _ID_DFR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_DFR0
@[reducible] def _CLIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._CLIDR
@[reducible] def TLBTR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .TLBTR
@[reducible] def FPSID : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .FPSID
@[reducible] def DBGDEVID : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .DBGDEVID
@[reducible] def _VTCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._VTCR
@[reducible] def _VPIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._VPIDR
@[reducible] def _VMPIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._VMPIDR
@[reducible] def _TTBCR2_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._TTBCR2_NS
@[reducible] def TTBCR2_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .TTBCR2_S
@[reducible] def _TRFCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._TRFCR
@[reducible] def _RMR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._RMR
@[reducible] def _PRRR_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._PRRR_NS
@[reducible] def PRRR_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PRRR_S
@[reducible] def _PMUSERENR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._PMUSERENR
@[reducible] def _PMSWINC : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._PMSWINC
@[reducible] def _PMSELR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._PMSELR
@[reducible] def _MVFR2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._MVFR2
@[reducible] def _MPIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._MPIDR
@[reducible] def _ISR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ISR
@[reducible] def _ID_PFR2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_PFR2
@[reducible] def _ID_MMFR5 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_MMFR5
@[reducible] def _ID_ISAR5 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_ISAR5
@[reducible] def _ID_ISAR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_ISAR0
@[reducible] def _ID_DFR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_DFR1
@[reducible] def _ID_AFR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ID_AFR0
@[reducible] def _ICV_RPR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_RPR
@[reducible] def _ICV_PMR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_PMR
@[reducible] def _ICV_IGRPEN1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_IGRPEN1
@[reducible] def _ICV_IGRPEN0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_IGRPEN0
@[reducible] def _ICV_IAR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_IAR1
@[reducible] def _ICV_IAR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_IAR0
@[reducible] def _ICV_HPPIR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_HPPIR1
@[reducible] def _ICV_HPPIR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_HPPIR0
@[reducible] def _ICV_EOIR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_EOIR1
@[reducible] def _ICV_EOIR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_EOIR0
@[reducible] def _ICV_DIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_DIR
@[reducible] def _ICV_CTLR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_CTLR
@[reducible] def _ICV_BPR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_BPR1
@[reducible] def _ICV_BPR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICV_BPR0
@[reducible] def _ICH_VTR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICH_VTR
@[reducible] def _ICH_VMCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICH_VMCR
@[reducible] def _ICH_MISR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICH_MISR
@[reducible] def _ICH_HCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICH_HCR
@[reducible] def _ICH_ELRSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICH_ELRSR
@[reducible] def _ICH_EISR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICH_EISR
@[reducible] def _ICC_SRE_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_SRE_S
@[reducible] def _ICC_SRE_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_SRE_NS
@[reducible] def _ICC_RPR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_RPR
@[reducible] def _ICC_PMR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_PMR
@[reducible] def _ICC_IGRPEN1_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_IGRPEN1_S
@[reducible] def _ICC_IGRPEN1_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_IGRPEN1_NS
@[reducible] def _ICC_IGRPEN0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_IGRPEN0
@[reducible] def _ICC_IAR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_IAR1
@[reducible] def _ICC_IAR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_IAR0
@[reducible] def _ICC_HSRE : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_HSRE
@[reducible] def _ICC_HPPIR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_HPPIR1
@[reducible] def _ICC_HPPIR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_HPPIR0
@[reducible] def _ICC_EOIR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_EOIR1
@[reducible] def _ICC_EOIR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_EOIR0
@[reducible] def _ICC_DIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_DIR
@[reducible] def _ICC_CTLR_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_CTLR_S
@[reducible] def _ICC_CTLR_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_CTLR_NS
@[reducible] def _ICC_BPR1_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_BPR1_S
@[reducible] def _ICC_BPR1_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_BPR1_NS
@[reducible] def _ICC_BPR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ICC_BPR0
@[reducible] def _HTRFCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HTRFCR
@[reducible] def _HTCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HTCR
@[reducible] def _HSTR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HSTR
@[reducible] def _HRMR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._HRMR
@[reducible] def _ERRSELR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERRSELR
@[reducible] def _ERRIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._ERRIDR
@[reducible] def _DBGVCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._DBGVCR
@[reducible] def _DBGDCCINT : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._DBGDCCINT
@[reducible] def _DBGCLAIMSET : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._DBGCLAIMSET
@[reducible] def _DBGCLAIMCLR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._DBGCLAIMCLR
@[reducible] def _DBGAUTHSTATUS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._DBGAUTHSTATUS
@[reducible] def _CTR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._CTR
@[reducible] def _CSSELR_NS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._CSSELR_NS
@[reducible] def CSSELR_S : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .CSSELR_S
@[reducible] def _CNTV_CTL : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._CNTV_CTL
@[reducible] def _CNTHV_CTL : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._CNTHV_CTL
@[reducible] def _CNTHVS_CTL : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._CNTHVS_CTL
@[reducible] def _CNTHPS_CTL : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._CNTHPS_CTL
@[reducible] def _CNTHCTL : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._CNTHCTL
@[reducible] def _CCSIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._CCSIDR
@[reducible] def _CCSIDR2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._CCSIDR2
@[reducible] def _AMUSERENR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._AMUSERENR
@[reducible] def _AMCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._AMCR
@[reducible] def _AMCNTENSET1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._AMCNTENSET1
@[reducible] def _AMCNTENSET0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._AMCNTENSET0
@[reducible] def _AMCNTENCLR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._AMCNTENCLR1
@[reducible] def _AMCNTENCLR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._AMCNTENCLR0
@[reducible] def _AMCGCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._AMCGCR
@[reducible] def _AMCFGR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 ._AMCFGR
@[reducible] def PMVIDSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMVIDSR
@[reducible] def PMPIDR4 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMPIDR4
@[reducible] def PMPIDR3 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMPIDR3
@[reducible] def PMPIDR2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMPIDR2
@[reducible] def PMPIDR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMPIDR1
@[reducible] def PMPIDR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMPIDR0
@[reducible] def PMMIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMMIR
@[reducible] def PMLSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMLSR
@[reducible] def PMLAR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMLAR
@[reducible] def PMITCTRL : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMITCTRL
@[reducible] def PMDEVTYPE : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMDEVTYPE
@[reducible] def PMDEVID : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMDEVID
@[reducible] def PMCIDR3 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMCIDR3
@[reducible] def PMCIDR2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMCIDR2
@[reducible] def PMCIDR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMCIDR1
@[reducible] def PMCIDR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMCIDR0
@[reducible] def PMCGCR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMCGCR0
@[reducible] def PMAUTHSTATUS : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .PMAUTHSTATUS
@[reducible] def JOSCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .JOSCR
@[reducible] def JMCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .JMCR
@[reducible] def JIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .JIDR
@[reducible] def ICC_MSRE : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .ICC_MSRE
@[reducible] def ICC_MGRPEN1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .ICC_MGRPEN1
@[reducible] def ICC_MCTLR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .ICC_MCTLR
@[reducible] def GITS_STATUSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GITS_STATUSR
@[reducible] def GITS_PARTIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GITS_PARTIDR
@[reducible] def GITS_MPIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GITS_MPIDR
@[reducible] def GITS_MPAMIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GITS_MPAMIDR
@[reducible] def GITS_IIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GITS_IIDR
@[reducible] def GITS_CTLR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GITS_CTLR
@[reducible] def GICV_STATUSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICV_STATUSR
@[reducible] def GICV_RPR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICV_RPR
@[reducible] def GICV_PMR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICV_PMR
@[reducible] def GICV_IAR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICV_IAR
@[reducible] def GICV_HPPIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICV_HPPIR
@[reducible] def GICV_EOIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICV_EOIR
@[reducible] def GICV_DIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICV_DIR
@[reducible] def GICV_CTLR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICV_CTLR
@[reducible] def GICV_BPR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICV_BPR
@[reducible] def GICV_AIAR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICV_AIAR
@[reducible] def GICV_AHPPIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICV_AHPPIR
@[reducible] def GICV_AEOIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICV_AEOIR
@[reducible] def GICV_ABPR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICV_ABPR
@[reducible] def GICR_WAKER : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICR_WAKER
@[reducible] def GICR_VSGIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICR_VSGIR
@[reducible] def GICR_VSGIPENDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICR_VSGIPENDR
@[reducible] def GICR_SYNCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICR_SYNCR
@[reducible] def GICR_STATUSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICR_STATUSR
@[reducible] def GICR_PARTIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICR_PARTIDR
@[reducible] def GICR_MPAMIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICR_MPAMIDR
@[reducible] def GICR_ISENABLER0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICR_ISENABLER0
@[reducible] def GICR_INMIR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICR_INMIR0
@[reducible] def GICR_IIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICR_IIDR
@[reducible] def GICR_CTLR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICR_CTLR
@[reducible] def GICM_TYPER : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICM_TYPER
@[reducible] def GICM_SETSPI_SR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICM_SETSPI_SR
@[reducible] def GICM_SETSPI_NSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICM_SETSPI_NSR
@[reducible] def GICM_IIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICM_IIDR
@[reducible] def GICM_CLRSPI_SR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICM_CLRSPI_SR
@[reducible] def GICM_CLRSPI_NSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICM_CLRSPI_NSR
@[reducible] def GICH_VTR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICH_VTR
@[reducible] def GICH_VMCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICH_VMCR
@[reducible] def GICH_MISR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICH_MISR
@[reducible] def GICH_HCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICH_HCR
@[reducible] def GICH_ELRSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICH_ELRSR
@[reducible] def GICH_EISR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICH_EISR
@[reducible] def GICD_TYPER2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICD_TYPER2
@[reducible] def GICD_STATUSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICD_STATUSR
@[reducible] def GICD_SGIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICD_SGIR
@[reducible] def GICD_SETSPI_SR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICD_SETSPI_SR
@[reducible] def GICD_SETSPI_NSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICD_SETSPI_NSR
@[reducible] def GICD_IIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICD_IIDR
@[reducible] def GICD_CTLR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICD_CTLR
@[reducible] def GICD_CLRSPI_SR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICD_CLRSPI_SR
@[reducible] def GICD_CLRSPI_NSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICD_CLRSPI_NSR
@[reducible] def GICC_STATUSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICC_STATUSR
@[reducible] def GICC_RPR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICC_RPR
@[reducible] def GICC_PMR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICC_PMR
@[reducible] def GICC_IAR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICC_IAR
@[reducible] def GICC_HPPIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICC_HPPIR
@[reducible] def GICC_EOIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICC_EOIR
@[reducible] def GICC_DIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICC_DIR
@[reducible] def GICC_BPR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICC_BPR
@[reducible] def GICC_AIAR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICC_AIAR
@[reducible] def GICC_AHPPIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICC_AHPPIR
@[reducible] def GICC_AEOIR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICC_AEOIR
@[reducible] def GICC_ABPR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .GICC_ABPR
@[reducible] def FCSEIDR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .FCSEIDR
@[reducible] def EDVIDSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .EDVIDSR
@[reducible] def EDRCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .EDRCR
@[reducible] def EDPRSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .EDPRSR
@[reducible] def EDPRCR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .EDPRCR
@[reducible] def EDPIDR4 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .EDPIDR4
@[reducible] def EDPIDR3 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .EDPIDR3
@[reducible] def EDPIDR2 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .EDPIDR2
@[reducible] def EDPIDR1 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .EDPIDR1
@[reducible] def EDPIDR0 : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .EDPIDR0
@[reducible] def EDLSR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .EDLSR
@[reducible] def EDLAR : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .EDLAR
@[reducible] def EDITCTRL : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) := Regs.ref_BitVec_32 .EDITCTRL
end Register
