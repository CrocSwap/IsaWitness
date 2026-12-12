module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGpr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenT
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysEL3TrapsDefs

/-! DISPRES W10b (definitions only, D338 WIP for modsys): the EL0 tail of SCXTNUM_EL0_SysRegWrite_9142402a828d0db8 as two verbatim continuation definitions, so the root proof can be split by module.

DISPRES W10b: the open root `SCXTNUM_EL0_SysRegWrite_9142402a828d0db8` in the stock terminal statement (`okT`,
the `#sys_gen_t` shape). The generator's single attempt exceeds the 45 s CPU budget because every step carries the
EL1/EL2/EL3 branches; here the `PSTATE` read is taken first (`EL = 0` under `ExecInvW`) and the `EL == EL0` test is
decided at once, so the stock driver only walks the EL0 branch. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

section
open ArmFull.Functions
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

/-- The EL0 tail of `SCXTNUM_EL0_SysRegWrite_9142402a828d0db8` from its `w__37` test (the source text, verbatim). -/
@[expose] public def scxtTailB (__SCR_EL3_FGTEn __HFGWTR_EL2_SCXTNUM_EL0 __SCTLR_EL2_TSCXT __SCR_EL3_EnSCXT __EDSCR_SDD : BitVec 1)
    (t : Int) : SailM Unit := do
  let w__37 ← (( do
    (pure ((← do
          if ((← do
               if ((← do
                    if ((← do
                         (EL2Enabled ())) : Bool)
                    then
                      (do
                        let w__29 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                        let w__30 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                        (pure (((((_get_HCR_EL2_Type_E2H w__29) +++ (_get_HCR_EL2_Type_TGE
                                w__30)) != 0b11#2) : Bool))))
                    else (pure false)) : Bool)
               then
                 (do
                   (IsFeatureImplemented FEAT_FGT))
               else (pure false)) : Bool)
          then
            (do
              (pure ((← do
                    let w__34 ← (( do (HaveEL EL3) ) : SailM Bool )
                    (pure (((! w__34) : Bool)))) || ((__SCR_EL3_FGTEn == 1#1) : Bool))))
          else (pure false)) && ((__HFGWTR_EL2_SCXTNUM_EL0 == 1#1) : Bool))) ) :
    SailM Bool )
  if (w__37 : Bool)
  then
    (do
      (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)))
  else
    (do
      let w__42 ← (( do
        (pure ((← do
              if ((← do
                   (EL2Enabled ())) : Bool)
              then
                (do
                  let w__39 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                  let w__40 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                  (pure (((((_get_HCR_EL2_Type_E2H w__39) +++ (_get_HCR_EL2_Type_TGE
                          w__40)) == 0b11#2) : Bool))))
              else (pure false)) && ((__SCTLR_EL2_TSCXT == 1#1) : Bool))) ) : SailM
        Bool )
      if (w__42 : Bool)
      then
        (do
          (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)))
      else
        (do
          let w__44 ← (( do
            (pure ((← do
                  (HaveEL EL3)) && ((__SCR_EL3_EnSCXT == 0#1) : Bool))) ) : SailM
            Bool )
          if (w__44 : Bool)
          then
            (do
              let w__46 ← (( do
                (pure ((← do
                      (Halted ())) && ((__EDSCR_SDD == 1#1) : Bool))) ) : SailM Bool
                )
              if (w__46 : Bool)
              then sailThrow ((Error_Undefined ()))
              else
                (do
                  (AArch64_SystemAccessTrap EL3 (BitVec.toNat 0x18#8))))
          else
            (do
              let w__47 ← (( do (X_read t 64) ) : SailM (BitVec 64) )
              writeReg SCXTNUM_EL0 w__47)))

/-- The EL0 tail of `SCXTNUM_EL0_SysRegWrite_9142402a828d0db8` from its `w__20` test (the source text, verbatim, with
the `w__37` tail as `scxtTailB`). -/
@[expose] public def scxtTailA (__SCTLR_EL1_TSCXT __HCR_EL2_TGE __HCR_EL2_EnSCXT __SCR_EL3_FGTEn __HFGWTR_EL2_SCXTNUM_EL0
    __SCTLR_EL2_TSCXT __SCR_EL3_EnSCXT __EDSCR_SDD : BitVec 1) (t : Int) : SailM Unit := do
  let w__20 ← (( do
    (pure ((← do
          let w__19 ← (( do
            if ((← do
                 (EL2Enabled ())) : Bool)
            then
              (do
                let w__17 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                let w__18 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                (pure (((((_get_HCR_EL2_Type_E2H w__17) +++ (_get_HCR_EL2_Type_TGE w__18)) == 0b11#2) : Bool))))
            else (pure false) ) : SailM Bool )
          (pure (((! w__19) : Bool)))) && ((__SCTLR_EL1_TSCXT == 1#1) : Bool))) ) : SailM
    Bool )
  if (w__20 : Bool)
  then
    (do
      let w__22 ← (( do
        (pure ((← do
              (EL2Enabled ())) && ((__HCR_EL2_TGE == 1#1) : Bool))) ) : SailM Bool )
      if (w__22 : Bool)
      then
        (do
          (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)))
      else
        (do
          (AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x18#8))))
  else
    (do
      let w__27 ← (( do
        (pure ((← do
              if ((← do
                   (EL2Enabled ())) : Bool)
              then
                (do
                  let w__24 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                  let w__25 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                  (pure (((((_get_HCR_EL2_Type_E2H w__24) +++ (_get_HCR_EL2_Type_TGE w__25)) != 0b11#2) : Bool))))
              else (pure false)) && ((__HCR_EL2_EnSCXT == 0#1) : Bool))) ) : SailM Bool )
      if (w__27 : Bool)
      then
        (do
          (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)))
      else
        (scxtTailB __SCR_EL3_FGTEn __HFGWTR_EL2_SCXTNUM_EL0 __SCTLR_EL2_TSCXT __SCR_EL3_EnSCXT __EDSCR_SDD t))

end

end IsaWitness.Std.Cycle.Proof.SysGen
