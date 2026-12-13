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

noncomputable def _get_EDPRCR_Type_CORENPDRQ (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def undefined_DBGPRCR_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector_at (ℓ.child 0) 32)


noncomputable def Mk_DBGPRCR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def DBGPRCR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _DBGPRCR ) : SailM DBGPRCR_Type )
  let w__0 ← (( do readReg DBGPRCR_EL1 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


noncomputable def CTI_SetEventLevel (id : CrossTriggerIn) (level : Signal) : Unit :=
  ()


noncomputable def SetInterruptRequestLevel (intid : InterruptID) (level : Signal) : SailM Unit := do
  let w__1 ← (( do
    if (((BEq.beq level Signal_High) : Bool) : Bool)
    then
      (do
        let w__0 ← (( do readReg __GIC_Active ) : SailM (Option InterruptID) )
        (pure (((bne w__0 (some intid)) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1 : Bool)
  then
    (do
      writeReg __GIC_Pending (some intid))
  else (pure (()))


/-- Type quantifiers: k_M : Nat, N : Nat, k_M > N ∧ k_M ≥ 0 ∧ 0 ≤ (N - 1) -/
noncomputable def Split (value_name : (BitVec k_M)) (N : Nat) : SailM ((BitVec (k_M - N)) × (BitVec N)) := do
  ArmFull.assert ((Sail.BitVec.length value_name) >b N) "sail-inputs/03-v8_base.sail:8065.17-8065.18"
  (pure (((Sail.BitVec.castWidth (Sail.BitVec.extractLsb value_name
      (Sail.Int.toNatChecked (((Sail.BitVec.length value_name) -i 1))) N)), (Sail.BitVec.castWidth (Sail.BitVec.extractLsb
      value_name (Sail.Int.toNatChecked ((N -i 1))) 0)))))


/-- Type quantifiers: k_round : Bool, shift : Int, value_name : Int -/
noncomputable def RShr (value_name : Int) (shift : Int) (round : Bool) : SailM Int := do
  ArmFull.assert (shift >b 0) "sail-inputs/03-v8_base.sail:8073.20-8073.21"
  (pure (if (round : Bool)
    then
      (Int.shiftr (value_name +i (Int.shiftl 1 (Sail.Int.toNatChecked ((shift -i 1)))))
        (Sail.Int.toNatChecked (shift)))
    else (Int.shiftr value_name (Sail.Int.toNatChecked (shift)))))


noncomputable def undefined_GCSCR_EL1_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_GCSCR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_GCSCR_EL1_Type_EXLOCKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)


noncomputable def _update_GCSCR_EL1_Type_EXLOCKEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)


noncomputable def _update_GCSCR_EL2_Type_EXLOCKEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)


noncomputable def _update_GCSCR_EL3_Type_EXLOCKEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)


noncomputable def _get_GCSCR_EL2_Type_EXLOCKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)


noncomputable def _get_GCSCR_EL3_Type_EXLOCKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)


noncomputable def _get_GCSCR_EL1_Type_PCRSEL (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _update_GCSCR_EL1_Type_PCRSEL (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _update_GCSCRE0_EL1_Type_PCRSEL (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _update_GCSCR_EL2_Type_PCRSEL (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _update_GCSCR_EL3_Type_PCRSEL (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _get_GCSCRE0_EL1_Type_PCRSEL (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _get_GCSCR_EL2_Type_PCRSEL (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _get_GCSCR_EL3_Type_PCRSEL (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _get_GCSCR_EL1_Type_PUSHMEn (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _update_GCSCR_EL1_Type_PUSHMEn (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _update_GCSCRE0_EL1_Type_PUSHMEn (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _update_GCSCR_EL2_Type_PUSHMEn (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _update_GCSCR_EL3_Type_PUSHMEn (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _get_GCSCRE0_EL1_Type_PUSHMEn (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _get_GCSCR_EL2_Type_PUSHMEn (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _get_GCSCR_EL3_Type_PUSHMEn (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _get_GCSCR_EL1_Type_RVCHKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)


noncomputable def _update_GCSCR_EL1_Type_RVCHKEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)


noncomputable def _update_GCSCRE0_EL1_Type_RVCHKEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)


noncomputable def _update_GCSCR_EL2_Type_RVCHKEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)


noncomputable def _update_GCSCR_EL3_Type_RVCHKEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)


noncomputable def _get_GCSCRE0_EL1_Type_RVCHKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)


noncomputable def _get_GCSCR_EL2_Type_RVCHKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)


noncomputable def _get_GCSCR_EL3_Type_RVCHKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)


noncomputable def _get_GCSCR_EL1_Type_STREn (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def _update_GCSCR_EL1_Type_STREn (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _update_GCSCRE0_EL1_Type_STREn (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _update_GCSCR_EL2_Type_STREn (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _update_GCSCR_EL3_Type_STREn (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _get_GCSCRE0_EL1_Type_STREn (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def _get_GCSCR_EL2_Type_STREn (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def _get_GCSCR_EL3_Type_STREn (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def undefined_GCSCR_EL2_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_GCSCR_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def undefined_GCSCR_EL3_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_GCSCR_EL3_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def undefined_MDSCR_EL1_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_MDSCR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_MDSCR_EL1_Type_EHBWE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 35 35)


noncomputable def _update_MDSCR_EL1_Type_EHBWE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 35 35 x)


noncomputable def _update_EDSCR2_Type_EHBWE (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _get_EDSCR2_Type_EHBWE (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _get_MDSCR_EL1_Type_EMBWE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 32 32)


noncomputable def _update_MDSCR_EL1_Type_EMBWE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 32 32 x)


noncomputable def _get_MDSCR_EL1_Type_KDE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 13 13)


noncomputable def _update_MDSCR_EL1_Type_KDE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 13 13 x)


noncomputable def _get_MDSCR_EL1_Type_MDE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 15 15)


noncomputable def _update_MDSCR_EL1_Type_MDE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 15 x)


noncomputable def undefined_OSLSR_EL1_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_OSLSR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_OSLSR_EL1_Type_OSLK (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _update_OSLSR_EL1_Type_OSLK (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _update_DBGOSLSR_Type_OSLK (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _update_EDPRSR_Type_OSLK (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 5 5 x)


noncomputable def _update_OSLAR_EL1_Type_OSLK (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _get_DBGOSLSR_Type_OSLK (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _get_EDPRSR_Type_OSLK (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)


noncomputable def _get_OSLAR_EL1_Type_OSLK (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _get_OSLSR_EL1_Type_OSLM (v : (BitVec 64)) : (BitVec 2) :=
  ((Sail.BitVec.extractLsb v 3 3) +++ (Sail.BitVec.extractLsb v 0 0))


noncomputable def _update_OSLSR_EL1_Type_OSLM (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange
    (Sail.BitVec.updateSubrange v 3 3
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked ((2 -i 1)))
        (Sail.Int.toNatChecked ((((2 -i 1) -i ((3 -i 3) +i 1)) +i 1))))) 0 0
    (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((2 -i 1) -i ((3 -i 3) +i 1))))
      (Sail.Int.toNatChecked (((((2 -i 1) -i ((3 -i 3) +i 1)) -i ((0 -i 0) +i 1)) +i 1)))))


noncomputable def _update_DBGOSLSR_Type_OSLM (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange
    (Sail.BitVec.updateSubrange v 3 3
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked ((2 -i 1)))
        (Sail.Int.toNatChecked ((((2 -i 1) -i ((3 -i 3) +i 1)) +i 1))))) 0 0
    (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((2 -i 1) -i ((3 -i 3) +i 1))))
      (Sail.Int.toNatChecked (((((2 -i 1) -i ((3 -i 3) +i 1)) -i ((0 -i 0) +i 1)) +i 1)))))


noncomputable def _get_DBGOSLSR_Type_OSLM (v : (BitVec 32)) : (BitVec 2) :=
  ((Sail.BitVec.extractLsb v 3 3) +++ (Sail.BitVec.extractLsb v 0 0))


noncomputable def _get_OSLSR_EL1_Type_nTT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _update_OSLSR_EL1_Type_nTT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _update_CTILSR_Type_nTT (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _update_DBGOSLSR_Type_nTT (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _update_EDLSR_Type_nTT (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _update_PMLSR_Type_nTT (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _get_CTILSR_Type_nTT (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _get_DBGOSLSR_Type_nTT (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _get_EDLSR_Type_nTT (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _get_PMLSR_Type_nTT (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def undefined_DBGOSLSR_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector_at (ℓ.child 0) 32)


noncomputable def Mk_DBGOSLSR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def DBGOSLSR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _DBGOSLSR ) : SailM DBGOSLSR_Type )
  let w__0 ← (( do readReg OSLSR_EL1 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


noncomputable def undefined_HCR_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector_at (ℓ.child 0) 32)


noncomputable def Mk_HCR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_HCR_Type_TAC (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)


noncomputable def _update_HCR_Type_TAC (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 21 21 x)


noncomputable def _get_HCR_Type_VA (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _update_HCR_Type_VA (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _update_DBGBVR_EL1_Type_VA (v : (BitVec 64)) (x : (BitVec 55)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange
    (Sail.BitVec.updateSubrange
      (Sail.BitVec.updateSubrange v 56 53
        (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked ((55 -i 1)))
          (Sail.Int.toNatChecked ((((55 -i 1) -i ((56 -i 53) +i 1)) +i 1))))) 52 49
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((55 -i 1) -i ((56 -i 53) +i 1))))
        (Sail.Int.toNatChecked (((((55 -i 1) -i ((56 -i 53) +i 1)) -i ((52 -i 49) +i 1)) +i 1)))))
    48 2
    (Sail.BitVec.extractLsb x
      (Sail.Int.toNatChecked ((((55 -i 1) -i ((56 -i 53) +i 1)) -i ((52 -i 49) +i 1))))
      (Sail.Int.toNatChecked ((((((55 -i 1) -i ((56 -i 53) +i 1)) -i ((52 -i 49) +i 1)) -i ((48 -i 2) +i 1)) +i 1)))))


noncomputable def _update_DBGBVR_Type_VA (v : (BitVec 32)) (x : (BitVec 30)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 2 x)


noncomputable def _update_DBGWVR_EL1_Type_VA (v : (BitVec 64)) (x : (BitVec 55)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange
    (Sail.BitVec.updateSubrange
      (Sail.BitVec.updateSubrange v 56 53
        (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked ((55 -i 1)))
          (Sail.Int.toNatChecked ((((55 -i 1) -i ((56 -i 53) +i 1)) +i 1))))) 52 49
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((55 -i 1) -i ((56 -i 53) +i 1))))
        (Sail.Int.toNatChecked (((((55 -i 1) -i ((56 -i 53) +i 1)) -i ((52 -i 49) +i 1)) +i 1)))))
    48 2
    (Sail.BitVec.extractLsb x
      (Sail.Int.toNatChecked ((((55 -i 1) -i ((56 -i 53) +i 1)) -i ((52 -i 49) +i 1))))
      (Sail.Int.toNatChecked ((((((55 -i 1) -i ((56 -i 53) +i 1)) -i ((52 -i 49) +i 1)) -i ((48 -i 2) +i 1)) +i 1)))))


noncomputable def _update_DBGWVR_Type_VA (v : (BitVec 32)) (x : (BitVec 30)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 2 x)


noncomputable def _get_DBGBVR_EL1_Type_VA (v : (BitVec 64)) : (BitVec 55) :=
  ((Sail.BitVec.extractLsb v 56 53) +++ ((Sail.BitVec.extractLsb v 52 49) +++ (Sail.BitVec.extractLsb
        v 48 2)))


noncomputable def _get_DBGBVR_Type_VA (v : (BitVec 32)) : (BitVec 30) :=
  (Sail.BitVec.extractLsb v 31 2)


noncomputable def _get_DBGWVR_EL1_Type_VA (v : (BitVec 64)) : (BitVec 55) :=
  ((Sail.BitVec.extractLsb v 56 53) +++ ((Sail.BitVec.extractLsb v 52 49) +++ (Sail.BitVec.extractLsb
        v 48 2)))


noncomputable def _get_DBGWVR_Type_VA (v : (BitVec 32)) : (BitVec 30) :=
  (Sail.BitVec.extractLsb v 31 2)


noncomputable def HCR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _HCR ) : SailM HCR_Type )
  let w__0 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


noncomputable def undefined_HSCTLR_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector_at (ℓ.child 0) 32)


noncomputable def Mk_HSCTLR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_HSCTLR_Type_LSMAOE (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)


noncomputable def _update_HSCTLR_Type_LSMAOE (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 4 4 x)


noncomputable def _update_SCTLR_EL1_Type_LSMAOE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 29 29 x)


noncomputable def _update_SCTLR_EL2_Type_LSMAOE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 29 29 x)


noncomputable def _update_SCTLR_Type_LSMAOE (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 4 4 x)


noncomputable def _get_SCTLR_EL1_Type_LSMAOE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)


noncomputable def _get_SCTLR_EL2_Type_LSMAOE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)


noncomputable def _get_SCTLR_Type_LSMAOE (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)


noncomputable def _get_HSCTLR_Type_nTLSMD (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _update_HSCTLR_Type_nTLSMD (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _update_SCTLR_EL1_Type_nTLSMD (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 28 28 x)


noncomputable def _update_SCTLR_EL2_Type_nTLSMD (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 28 28 x)


noncomputable def _update_SCTLR_Type_nTLSMD (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _get_SCTLR_EL1_Type_nTLSMD (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 28 28)


noncomputable def _get_SCTLR_EL2_Type_nTLSMD (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 28 28)


noncomputable def _get_SCTLR_Type_nTLSMD (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def undefined_SCTLR_EL2_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_SCTLR_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_SCTLR_EL2_Type_ATA0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 42 42)


noncomputable def _update_SCTLR_EL2_Type_ATA0 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 42 42 x)


noncomputable def _update_SCTLR_EL1_Type_ATA0 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 42 42 x)


noncomputable def _get_SCTLR_EL1_Type_ATA0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 42 42)


noncomputable def _get_SCTLR_EL2_Type_BT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 36 36)


noncomputable def _update_SCTLR_EL2_Type_BT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 36 36 x)


noncomputable def _update_DBGBCR_EL1_Type_BT (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 20 x)


noncomputable def _update_DBGBCR_Type_BT (v : (BitVec 32)) (x : (BitVec 4)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 23 20 x)


noncomputable def _update_ID_AA64PFR1_EL1_Type_BT (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 0 x)


noncomputable def _update_SCTLR_EL3_Type_BT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 36 36 x)


noncomputable def _get_DBGBCR_EL1_Type_BT (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 23 20)


noncomputable def _get_DBGBCR_Type_BT (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 23 20)


noncomputable def _get_ID_AA64PFR1_EL1_Type_BT (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)


noncomputable def _get_SCTLR_EL3_Type_BT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 36 36)


noncomputable def _get_SCTLR_EL2_Type_BT0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 35 35)


noncomputable def _update_SCTLR_EL2_Type_BT0 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 35 35 x)


noncomputable def _update_SCTLR_EL1_Type_BT0 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 35 35 x)


noncomputable def _get_SCTLR_EL1_Type_BT0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 35 35)


noncomputable def _get_SCTLR_EL2_Type_CMOW (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 32 32)


noncomputable def _update_SCTLR_EL2_Type_CMOW (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 32 32 x)


noncomputable def _update_HCRX_EL2_Type_CMOW (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _update_ID_AA64MMFR1_EL1_Type_CMOW (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 59 56 x)


noncomputable def _update_SCTLR_EL1_Type_CMOW (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 32 32 x)


noncomputable def _get_HCRX_EL2_Type_CMOW (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def _get_ID_AA64MMFR1_EL1_Type_CMOW (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 59 56)


noncomputable def _get_SCTLR_EL1_Type_CMOW (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 32 32)


noncomputable def _get_SCTLR_EL2_Type_EIS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)


noncomputable def _update_SCTLR_EL2_Type_EIS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)


noncomputable def _update_SCTLR_EL1_Type_EIS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)


noncomputable def _update_SCTLR_EL3_Type_EIS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)


noncomputable def _get_SCTLR_EL1_Type_EIS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)


noncomputable def _get_SCTLR_EL3_Type_EIS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)


noncomputable def _get_SCTLR_EL2_Type_EOS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)


noncomputable def _update_SCTLR_EL2_Type_EOS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)


noncomputable def _update_SCTLR_EL1_Type_EOS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)


noncomputable def _update_SCTLR_EL3_Type_EOS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)


noncomputable def _get_SCTLR_EL1_Type_EOS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)


noncomputable def _get_SCTLR_EL3_Type_EOS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)


noncomputable def _get_SCTLR_EL2_Type_EnALS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 56 56)


noncomputable def _update_SCTLR_EL2_Type_EnALS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 56 56 x)


noncomputable def _update_HCRX_EL2_Type_EnALS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _update_SCTLR_EL1_Type_EnALS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 56 56 x)


noncomputable def _get_HCRX_EL2_Type_EnALS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _get_SCTLR_EL1_Type_EnALS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 56 56)


noncomputable def _get_SCTLR_EL2_Type_EnASR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 54 54)


noncomputable def _update_SCTLR_EL2_Type_EnASR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 54 54 x)


noncomputable def _update_HCRX_EL2_Type_EnASR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _update_SCTLR_EL1_Type_EnASR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 54 54 x)


noncomputable def _get_HCRX_EL2_Type_EnASR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _get_SCTLR_EL1_Type_EnASR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 54 54)


noncomputable def _get_SCTLR_EL2_Type_EnDA (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 27 27)


noncomputable def _update_SCTLR_EL2_Type_EnDA (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 27 27 x)


noncomputable def _update_SCTLR_EL1_Type_EnDA (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 27 27 x)


noncomputable def _update_SCTLR_EL3_Type_EnDA (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 27 27 x)


end ArmFull.Functions
