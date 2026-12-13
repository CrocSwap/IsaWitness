module public import Sail
public import ArmFull.Defs
public import ArmFull.SpecializationV1
public import ArmFull.AbstractReal
public import ArmFull.ArmExtrasFork
public import ArmFull.Fn.M0000
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0044
public import ArmFull.Fn.M0086
public import ArmFull.Fn.M0087
public import ArmFull.Fn.M0144
public import ArmFull.Fn.M0159
public import ArmFull.Fn.M0201
public import ArmFull.Fn.M0202
public import ArmFull.Fn.M0214
public import ArmFull.Fn.M0227
public import ArmFull.Fn.M0243
public import ArmFull.Fn.M1197 set_option backward.proofsInPublic true @[expose] public section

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

/-- Type quantifiers: m : Nat, n : Nat, shift_n : Int, t : Nat, 0 ≤ t ∧
  t ≤ 15 ∧ 0 ≤ n ∧ n ≤ 15 ∧ 0 ≤ m ∧ m ≤ 15 -/
noncomputable def execute_aarch32_instrs_LDR_r_OpT_A_txt (m : Nat) (n : Nat) (shift_n : Int) (shift_t : SRType) (t : Nat) : SailM Unit := do
  let w__0 ← (( do (R_read m) ) : SailM (BitVec 32) )
  let w__1 ← (( do readReg PSTATE ) : SailM ProcState )
  let offset ← (( do (Shift w__0 shift_t shift_n w__1.C) ) : SailM (BitVec 32) )
  let w__2 ← (( do (R_read n) ) : SailM (BitVec 32) )
  let offset_addr : (BitVec 32) := (w__2 + offset)
  let address : (BitVec 32) := offset_addr
  let _ : Unit :=
    if ((t != 15) : Bool)
    then (AArch32_SetLSInstructionSyndrome 4 false t false)
    else ()
  let data ← (( do (MemU_read address 4) ) : SailM (BitVec 32) )
  if ((t == 15) : Bool)
  then
    (do
      if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb address 1 0)) == 0b00#2) : Bool)
      then
        (do
          (LoadWritePC data))
      else sailThrow ((Error_Unpredictable ())))
  else
    (do
      (R_set t data))


/-- Type quantifiers: k_add : Bool, k_index : Bool, n : Nat, t : Nat, k_wback : Bool, 0 ≤ t ∧
  t ≤ 15 ∧ 0 ≤ n ∧ n ≤ 15 -/
noncomputable def execute_aarch32_instrs_LDRSB_i_Op_A_txt (add : Bool) (imm32 : (BitVec 32)) (index : Bool) (n : Nat) (t : Nat) (wback : Bool) : SailM Unit := do
  let offset_addr ← (( do
    if (add : Bool)
    then
      (do
        let w__0 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__0 + imm32))))
    else
      (do
        let w__1 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__1 - imm32)))) ) : SailM (BitVec 32) )
  let address ← (( do
    if (index : Bool)
    then (pure (offset_addr))
    else
      (do
        (R_read n)) ) : SailM (BitVec 32) )
  let _ : Unit :=
    if (((! wback) && (t != 15)) : Bool)
    then (AArch32_SetLSInstructionSyndrome 1 true t false)
    else ()
  let w__3 ← (( do (MemU_read address 1) ) : SailM (BitVec (8 * 1)) )
  (R_set t (sign_extend w__3 32))
  if (wback : Bool)
  then
    (do
      (R_set n offset_addr))
  else (pure (()))


/-- Type quantifiers: k_add : Bool, t : Nat, 0 ≤ t ∧ t ≤ 15 -/
noncomputable def execute_aarch32_instrs_LDRSB_l_Op_A_txt (add : Bool) (imm32 : (BitVec 32)) (t : Nat) : SailM Unit := do
  let w__0 ← (( do (PC_read__1 ()) ) : SailM (BitVec 32) )
  let base : (BitVec 32) := (Align_bits w__0 4)
  let address : (BitVec 32) :=
    if (add : Bool)
    then (base + imm32)
    else (base - imm32)
  let _ : Unit :=
    if ((t != 15) : Bool)
    then (AArch32_SetLSInstructionSyndrome 1 true t false)
    else ()
  let w__1 ← (( do (MemU_read address 1) ) : SailM (BitVec (8 * 1)) )
  (R_set t (sign_extend w__1 32))


/-- Type quantifiers: k_add : Bool, k_index : Bool, m : Nat, n : Nat, shift_n : Int, t : Nat, k_wback
  : Bool, 0 ≤ t ∧ t ≤ 15 ∧ 0 ≤ n ∧ n ≤ 15 ∧ 0 ≤ m ∧ m ≤ 15 -/
noncomputable def execute_aarch32_instrs_LDRSB_r_Op_A_txt (add : Bool) (index : Bool) (m : Nat) (n : Nat) (shift_n : Int) (shift_t : SRType) (t : Nat) (wback : Bool) : SailM Unit := do
  let w__0 ← (( do (R_read m) ) : SailM (BitVec 32) )
  let w__1 ← (( do readReg PSTATE ) : SailM ProcState )
  let offset ← (( do (Shift w__0 shift_t shift_n w__1.C) ) : SailM (BitVec 32) )
  let offset_addr ← (( do
    if (add : Bool)
    then
      (do
        let w__2 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__2 + offset))))
    else
      (do
        let w__3 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__3 - offset)))) ) : SailM (BitVec 32) )
  let address ← (( do
    if (index : Bool)
    then (pure (offset_addr))
    else
      (do
        (R_read n)) ) : SailM (BitVec 32) )
  let _ : Unit :=
    if (((! wback) && (t != 15)) : Bool)
    then (AArch32_SetLSInstructionSyndrome 1 true t false)
    else ()
  let w__5 ← (( do (MemU_read address 1) ) : SailM (BitVec (8 * 1)) )
  (R_set t (sign_extend w__5 32))
  if (wback : Bool)
  then
    (do
      (R_set n offset_addr))
  else (pure (()))


/-- Type quantifiers: k_add : Bool, m : Int, n : Nat, k_postindex : Bool, k_register_form : Bool, t
  : Nat, 0 ≤ t ∧ t ≤ 15 ∧ 0 ≤ n ∧ n ≤ 15 -/
noncomputable def execute_aarch32_instrs_LDRSBT_Op_A_txt (add : Bool) (imm32 : (BitVec 32)) (m : Int) (n : Nat) (postindex : Bool) (register_form : Bool) (t : Nat) : SailM Unit := do
  let w__0 ← (( do readReg PSTATE ) : SailM ProcState )
  if ((w__0.EL == EL2) : Bool)
  then sailThrow ((Error_Unpredictable ()))
  else (pure (()))
  let offset ← (( do
    if (register_form : Bool)
    then
      (do
        (R_read m))
    else (pure (imm32)) ) : SailM (BitVec 32) )
  let offset_addr ← (( do
    if (add : Bool)
    then
      (do
        let w__2 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__2 + offset))))
    else
      (do
        let w__3 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__3 - offset)))) ) : SailM (BitVec 32) )
  let address ← (( do
    if (postindex : Bool)
    then
      (do
        (R_read n))
    else (pure (offset_addr)) ) : SailM (BitVec 32) )
  let w__6 ← (( do
    if ((((! postindex) && (t != 15)) : Bool) : Bool)
    then
      (do
        let w__5 ← (( do readReg PSTATE ) : SailM ProcState )
        (pure (((w__5.T == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  let _ : Unit :=
    if (w__6 : Bool)
    then (AArch32_SetLSInstructionSyndrome 1 true t false)
    else ()
  let w__7 ← (( do (MemU_unpriv_read address 1) ) : SailM (BitVec (8 * 1)) )
  (R_set t (sign_extend w__7 32))
  if (postindex : Bool)
  then
    (do
      (R_set n offset_addr))
  else (pure (()))


/-- Type quantifiers: k_add : Bool, k_index : Bool, n : Nat, t : Nat, k_wback : Bool, 0 ≤ t ∧
  t ≤ 15 ∧ 0 ≤ n ∧ n ≤ 15 -/
noncomputable def execute_aarch32_instrs_LDRSH_i_Op_A_txt (add : Bool) (imm32 : (BitVec 32)) (index : Bool) (n : Nat) (t : Nat) (wback : Bool) : SailM Unit := do
  let offset_addr ← (( do
    if (add : Bool)
    then
      (do
        let w__0 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__0 + imm32))))
    else
      (do
        let w__1 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__1 - imm32)))) ) : SailM (BitVec 32) )
  let address ← (( do
    if (index : Bool)
    then (pure (offset_addr))
    else
      (do
        (R_read n)) ) : SailM (BitVec 32) )
  let _ : Unit :=
    if (((! wback) && (t != 15)) : Bool)
    then (AArch32_SetLSInstructionSyndrome 2 true t false)
    else ()
  let data ← (( do (MemU_read address 2) ) : SailM (BitVec 16) )
  if (wback : Bool)
  then
    (do
      (R_set n offset_addr))
  else (pure (()))
  (R_set t (sign_extend data 32))


/-- Type quantifiers: k_add : Bool, t : Nat, 0 ≤ t ∧ t ≤ 15 -/
noncomputable def execute_aarch32_instrs_LDRSH_l_Op_A_txt (add : Bool) (imm32 : (BitVec 32)) (t : Nat) : SailM Unit := do
  let w__0 ← (( do (PC_read__1 ()) ) : SailM (BitVec 32) )
  let base : (BitVec 32) := (Align_bits w__0 4)
  let address : (BitVec 32) :=
    if (add : Bool)
    then (base + imm32)
    else (base - imm32)
  let _ : Unit :=
    if ((t != 15) : Bool)
    then (AArch32_SetLSInstructionSyndrome 2 true t false)
    else ()
  let data ← (( do (MemU_read address 2) ) : SailM (BitVec 16) )
  (R_set t (sign_extend data 32))


/-- Type quantifiers: k_add : Bool, k_index : Bool, m : Nat, n : Nat, shift_n : Int, t : Nat, k_wback
  : Bool, 0 ≤ t ∧ t ≤ 15 ∧ 0 ≤ n ∧ n ≤ 15 ∧ 0 ≤ m ∧ m ≤ 15 -/
noncomputable def execute_aarch32_instrs_LDRSH_r_Op_A_txt (add : Bool) (index : Bool) (m : Nat) (n : Nat) (shift_n : Int) (shift_t : SRType) (t : Nat) (wback : Bool) : SailM Unit := do
  let w__0 ← (( do (R_read m) ) : SailM (BitVec 32) )
  let w__1 ← (( do readReg PSTATE ) : SailM ProcState )
  let offset ← (( do (Shift w__0 shift_t shift_n w__1.C) ) : SailM (BitVec 32) )
  let offset_addr ← (( do
    if (add : Bool)
    then
      (do
        let w__2 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__2 + offset))))
    else
      (do
        let w__3 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__3 - offset)))) ) : SailM (BitVec 32) )
  let address ← (( do
    if (index : Bool)
    then (pure (offset_addr))
    else
      (do
        (R_read n)) ) : SailM (BitVec 32) )
  let _ : Unit :=
    if (((! wback) && (t != 15)) : Bool)
    then (AArch32_SetLSInstructionSyndrome 2 true t false)
    else ()
  let data ← (( do (MemU_read address 2) ) : SailM (BitVec 16) )
  if (wback : Bool)
  then
    (do
      (R_set n offset_addr))
  else (pure (()))
  (R_set t (sign_extend data 32))


/-- Type quantifiers: k_add : Bool, m : Int, n : Nat, k_postindex : Bool, k_register_form : Bool, t
  : Nat, 0 ≤ t ∧ t ≤ 15 ∧ 0 ≤ n ∧ n ≤ 15 -/
noncomputable def execute_aarch32_instrs_LDRSHT_Op_A_txt (add : Bool) (imm32 : (BitVec 32)) (m : Int) (n : Nat) (postindex : Bool) (register_form : Bool) (t : Nat) : SailM Unit := do
  let w__0 ← (( do readReg PSTATE ) : SailM ProcState )
  if ((w__0.EL == EL2) : Bool)
  then sailThrow ((Error_Unpredictable ()))
  else (pure (()))
  let offset ← (( do
    if (register_form : Bool)
    then
      (do
        (R_read m))
    else (pure (imm32)) ) : SailM (BitVec 32) )
  let offset_addr ← (( do
    if (add : Bool)
    then
      (do
        let w__2 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__2 + offset))))
    else
      (do
        let w__3 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__3 - offset)))) ) : SailM (BitVec 32) )
  let address ← (( do
    if (postindex : Bool)
    then
      (do
        (R_read n))
    else (pure (offset_addr)) ) : SailM (BitVec 32) )
  let w__6 ← (( do
    if ((((! postindex) && (t != 15)) : Bool) : Bool)
    then
      (do
        let w__5 ← (( do readReg PSTATE ) : SailM ProcState )
        (pure (((w__5.T == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  let _ : Unit :=
    if (w__6 : Bool)
    then (AArch32_SetLSInstructionSyndrome 2 true t false)
    else ()
  let data ← (( do (MemU_unpriv_read address 2) ) : SailM (BitVec 16) )
  if (postindex : Bool)
  then
    (do
      (R_set n offset_addr))
  else (pure (()))
  (R_set t (sign_extend data 32))


/-- Type quantifiers: k_add : Bool, m : Int, n : Nat, k_postindex : Bool, k_register_form : Bool, shift_n
  : Int, t : Nat, 0 ≤ t ∧ t ≤ 15 ∧ 0 ≤ n ∧ n ≤ 15 -/
noncomputable def execute_aarch32_instrs_LDRT_Op_A_txt (add : Bool) (imm32 : (BitVec 32)) (m : Int) (n : Nat) (postindex : Bool) (register_form : Bool) (shift_n : Int) (shift_t : SRType) (t : Nat) : SailM Unit := do
  let w__0 ← (( do readReg PSTATE ) : SailM ProcState )
  if ((w__0.EL == EL2) : Bool)
  then sailThrow ((Error_Unpredictable ()))
  else (pure (()))
  let offset ← (( do
    if (register_form : Bool)
    then
      (do
        let w__1 ← (( do (R_read m) ) : SailM (BitVec 32) )
        let w__2 ← (( do readReg PSTATE ) : SailM ProcState )
        (Shift w__1 shift_t shift_n w__2.C))
    else (pure (imm32)) ) : SailM (BitVec 32) )
  let offset_addr ← (( do
    if (add : Bool)
    then
      (do
        let w__4 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__4 + offset))))
    else
      (do
        let w__5 ← (( do (R_read n) ) : SailM (BitVec 32) )
        (pure ((w__5 - offset)))) ) : SailM (BitVec 32) )
  let address ← (( do
    if (postindex : Bool)
    then
      (do
        (R_read n))
    else (pure (offset_addr)) ) : SailM (BitVec 32) )
  let w__8 ← (( do
    if ((((! postindex) && (t != 15)) : Bool) : Bool)
    then
      (do
        let w__7 ← (( do readReg PSTATE ) : SailM ProcState )
        (pure (((w__7.T == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  let _ : Unit :=
    if (w__8 : Bool)
    then (AArch32_SetLSInstructionSyndrome 4 false t false)
    else ()
  let data ← (( do (MemU_unpriv_read address 4) ) : SailM (BitVec 32) )
  if (postindex : Bool)
  then
    (do
      (R_set n offset_addr))
  else (pure (()))
  (R_set t data)


/-- Type quantifiers: cp : Nat, t : Nat, 0 ≤ t ∧ t ≤ 15 ∧ List.elem cp [14, 15] -/
noncomputable def execute_aarch32_instrs_MCR_Op_A_txt (cp : Nat) (t : Nat) : SailM Unit := do
  let w__0 ← (( do (ThisInstr ()) ) : SailM (BitVec 32) )
  (AArch32_SysRegWrite cp w__0 t)


/-- Type quantifiers: k_UnalignedAllowed : Bool -/
noncomputable def execute_aarch32_instrs_POP_Op_A_txt (UnalignedAllowed : Bool) (registers : (BitVec 16)) : SailM Unit := do
  let address ← (( do (R_read 13) ) : SailM (BitVec 32) )
  let address ← (( do
    let loop_i_lower : Nat := 0
    let loop_i_upper : Nat := 14
    (do
      let mut loop_vars := address
      for i in [loop_i_lower:loop_i_upper:1]i do
        let address := loop_vars
        loop_vars ← do
          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers
                   (Sail.Int.toNatChecked (i)))])) == 1#1) : Bool)
          then
            (do
              let w__2 ← (( do
                if (UnalignedAllowed : Bool)
                then
                  (do
                    (MemU_read address 4))
                else
                  (do
                    (MemA_read address 4)) ) : SailM (BitVec 32) )
              (R_set i w__2)
              let address : (BitVec 32) := (BitVec.addInt address 4)
              (pure (address)))
          else (pure (address))
      (pure loop_vars)) ) : SailM (BitVec 32) )
  if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers 15)])) == 1#1) : Bool)
  then
    (do
      if (UnalignedAllowed : Bool)
      then
        (do
          if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb address 1 0)) == 0b00#2) : Bool)
          then
            (do
              let w__3 ← (( do (MemU_read address 4) ) : SailM (BitVec (8 * 4)) )
              (LoadWritePC w__3))
          else sailThrow ((Error_Unpredictable ())))
      else
        (do
          let w__4 ← (( do (MemA_read address 4) ) : SailM (BitVec (8 * 4)) )
          (LoadWritePC w__4)))
  else (pure (()))
  if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers 13)])) == 0#1) : Bool)
  then
    (do
      let w__5 ← (( do (R_read 13) ) : SailM (BitVec 32) )
      (R_set 13 (BitVec.addInt w__5 (4 *i (BitCount registers)))))
  else (pure (()))
  if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers 13)])) == 1#1) : Bool)
  then
    (do
      let w__6 ← (( do (__UNKNOWN_bits 32) ) : SailM (BitVec 32) )
      (R_set 13 w__6))
  else (pure (()))


/-- Type quantifiers: k_UnalignedAllowed : Bool -/
noncomputable def execute_aarch32_instrs_PUSH_Op_A_txt (UnalignedAllowed : Bool) (registers : (BitVec 16)) : SailM Unit := do
  let w__0 ← (( do (R_read 13) ) : SailM (BitVec 32) )
  let address : (BitVec 32) := (BitVec.subInt w__0 (4 *i (BitCount registers)))
  let address ← (( do
    let loop_i_lower : Nat := 0
    let loop_i_upper : Nat := 14
    (do
      let mut loop_vars := address
      for i in [loop_i_lower:loop_i_upper:1]i do
        let address := loop_vars
        loop_vars ← do
          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers
                   (Sail.Int.toNatChecked (i)))])) == 1#1) : Bool)
          then
            (do
              if (((i == 13) && (i != (LowestSetBit registers))) : Bool)
              then
                (do
                  let w__1 ← (( do (__UNKNOWN_bits 32) ) : SailM (BitVec (8 * 4)) )
                  (MemA_set address 4 w__1))
              else
                (do
                  if (UnalignedAllowed : Bool)
                  then
                    (do
                      let w__2 ← (( do (R_read i) ) : SailM (BitVec 32) )
                      (MemU_set address 4 w__2))
                  else
                    (do
                      let w__3 ← (( do (R_read i) ) : SailM (BitVec 32) )
                      (MemA_set address 4 w__3)))
              let address : (BitVec 32) := (BitVec.addInt address 4)
              (pure (address)))
          else (pure (address))
      (pure loop_vars)) ) : SailM (BitVec 32) )
  if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers 15)])) == 1#1) : Bool)
  then
    (do
      if (UnalignedAllowed : Bool)
      then
        (do
          let w__4 ← (( do (PCStoreValue ()) ) : SailM (BitVec 32) )
          (MemU_set address 4 w__4))
      else
        (do
          let w__5 ← (( do (PCStoreValue ()) ) : SailM (BitVec 32) )
          (MemA_set address 4 w__5)))
  else (pure (()))
  let w__6 ← (( do (R_read 13) ) : SailM (BitVec 32) )
  (R_set 13 (BitVec.subInt w__6 (4 *i (BitCount registers))))


/-- Type quantifiers: n : Nat, k_wback : Bool, 0 ≤ n ∧ n ≤ 15 -/
noncomputable def execute_aarch32_instrs_STM_Op_A_txt (n : Nat) (registers : (BitVec 16)) (wback : Bool) : SailM Unit := do
  let address ← (( do (R_read n) ) : SailM (BitVec 32) )
  let address ← (( do
    let loop_i_lower : Nat := 0
    let loop_i_upper : Nat := 14
    (do
      let mut loop_vars := address
      for i in [loop_i_lower:loop_i_upper:1]i do
        let address := loop_vars
        loop_vars ← do
          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers
                   (Sail.Int.toNatChecked (i)))])) == 1#1) : Bool)
          then
            (do
              if ((((i == n) && wback) && (i != (LowestSetBit registers))) : Bool)
              then
                (do
                  let w__0 ← (( do (__UNKNOWN_bits 32) ) : SailM (BitVec (8 * 4)) )
                  (MemS_set address 4 w__0))
              else
                (do
                  let w__1 ← (( do (R_read i) ) : SailM (BitVec 32) )
                  (MemS_set address 4 w__1))
              let address : (BitVec 32) := (BitVec.addInt address 4)
              (pure (address)))
          else (pure (address))
      (pure loop_vars)) ) : SailM (BitVec 32) )
  if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers 15)])) == 1#1) : Bool)
  then
    (do
      let w__2 ← (( do (PCStoreValue ()) ) : SailM (BitVec 32) )
      (MemS_set address 4 w__2))
  else (pure (()))
  if (wback : Bool)
  then
    (do
      let w__3 ← (( do (R_read n) ) : SailM (BitVec 32) )
      (R_set n (BitVec.addInt w__3 (4 *i (BitCount registers)))))
  else (pure (()))


/-- Type quantifiers: n : Nat, k_wback : Bool, 0 ≤ n ∧ n ≤ 15 -/
noncomputable def execute_aarch32_instrs_STMDA_Op_A_txt (n : Nat) (registers : (BitVec 16)) (wback : Bool) : SailM Unit := do
  let w__0 ← (( do (R_read n) ) : SailM (BitVec 32) )
  let address : (BitVec 32) := (BitVec.addInt (BitVec.subInt w__0 (4 *i (BitCount registers))) 4)
  let address ← (( do
    let loop_i_lower : Nat := 0
    let loop_i_upper : Nat := 14
    (do
      let mut loop_vars := address
      for i in [loop_i_lower:loop_i_upper:1]i do
        let address := loop_vars
        loop_vars ← do
          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers
                   (Sail.Int.toNatChecked (i)))])) == 1#1) : Bool)
          then
            (do
              if ((((i == n) && wback) && (i != (LowestSetBit registers))) : Bool)
              then
                (do
                  let w__1 ← (( do (__UNKNOWN_bits 32) ) : SailM (BitVec (8 * 4)) )
                  (MemS_set address 4 w__1))
              else
                (do
                  let w__2 ← (( do (R_read i) ) : SailM (BitVec 32) )
                  (MemS_set address 4 w__2))
              let address : (BitVec 32) := (BitVec.addInt address 4)
              (pure (address)))
          else (pure (address))
      (pure loop_vars)) ) : SailM (BitVec 32) )
  if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers 15)])) == 1#1) : Bool)
  then
    (do
      let w__3 ← (( do (PCStoreValue ()) ) : SailM (BitVec 32) )
      (MemS_set address 4 w__3))
  else (pure (()))
  if (wback : Bool)
  then
    (do
      let w__4 ← (( do (R_read n) ) : SailM (BitVec 32) )
      (R_set n (BitVec.subInt w__4 (4 *i (BitCount registers)))))
  else (pure (()))


/-- Type quantifiers: n : Nat, k_wback : Bool, 0 ≤ n ∧ n ≤ 15 -/
noncomputable def execute_aarch32_instrs_STMDB_Op_A_txt (n : Nat) (registers : (BitVec 16)) (wback : Bool) : SailM Unit := do
  let w__0 ← (( do (R_read n) ) : SailM (BitVec 32) )
  let address : (BitVec 32) := (BitVec.subInt w__0 (4 *i (BitCount registers)))
  let address ← (( do
    let loop_i_lower : Nat := 0
    let loop_i_upper : Nat := 14
    (do
      let mut loop_vars := address
      for i in [loop_i_lower:loop_i_upper:1]i do
        let address := loop_vars
        loop_vars ← do
          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers
                   (Sail.Int.toNatChecked (i)))])) == 1#1) : Bool)
          then
            (do
              if ((((i == n) && wback) && (i != (LowestSetBit registers))) : Bool)
              then
                (do
                  let w__1 ← (( do (__UNKNOWN_bits 32) ) : SailM (BitVec (8 * 4)) )
                  (MemS_set address 4 w__1))
              else
                (do
                  let w__2 ← (( do (R_read i) ) : SailM (BitVec 32) )
                  (MemS_set address 4 w__2))
              let address : (BitVec 32) := (BitVec.addInt address 4)
              (pure (address)))
          else (pure (address))
      (pure loop_vars)) ) : SailM (BitVec 32) )
  if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers 15)])) == 1#1) : Bool)
  then
    (do
      let w__3 ← (( do (PCStoreValue ()) ) : SailM (BitVec 32) )
      (MemS_set address 4 w__3))
  else (pure (()))
  if (wback : Bool)
  then
    (do
      let w__4 ← (( do (R_read n) ) : SailM (BitVec 32) )
      (R_set n (BitVec.subInt w__4 (4 *i (BitCount registers)))))
  else (pure (()))


/-- Type quantifiers: n : Nat, k_wback : Bool, 0 ≤ n ∧ n ≤ 15 -/
noncomputable def execute_aarch32_instrs_STMIB_Op_A_txt (n : Nat) (registers : (BitVec 16)) (wback : Bool) : SailM Unit := do
  let w__0 ← (( do (R_read n) ) : SailM (BitVec 32) )
  let address : (BitVec 32) := (BitVec.addInt w__0 4)
  let address ← (( do
    let loop_i_lower : Nat := 0
    let loop_i_upper : Nat := 14
    (do
      let mut loop_vars := address
      for i in [loop_i_lower:loop_i_upper:1]i do
        let address := loop_vars
        loop_vars ← do
          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers
                   (Sail.Int.toNatChecked (i)))])) == 1#1) : Bool)
          then
            (do
              if ((((i == n) && wback) && (i != (LowestSetBit registers))) : Bool)
              then
                (do
                  let w__1 ← (( do (__UNKNOWN_bits 32) ) : SailM (BitVec (8 * 4)) )
                  (MemS_set address 4 w__1))
              else
                (do
                  let w__2 ← (( do (R_read i) ) : SailM (BitVec 32) )
                  (MemS_set address 4 w__2))
              let address : (BitVec 32) := (BitVec.addInt address 4)
              (pure (address)))
          else (pure (address))
      (pure loop_vars)) ) : SailM (BitVec 32) )
  if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access registers 15)])) == 1#1) : Bool)
  then
    (do
      let w__3 ← (( do (PCStoreValue ()) ) : SailM (BitVec 32) )
      (MemS_set address 4 w__3))
  else (pure (()))
  if (wback : Bool)
  then
    (do
      let w__4 ← (( do (R_read n) ) : SailM (BitVec 32) )
      (R_set n (BitVec.addInt w__4 (4 *i (BitCount registers)))))
  else (pure (()))


end ArmFull.Functions
