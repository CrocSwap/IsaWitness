/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Reads

@[expose] public noncomputable section

/-! # LOAD/STORE kit: the shared single-register execute body

The general single-register execute functions (`…_immediate_signed_post_idx`, `…_register`; the
unsigned-offset
decodes call the former) share one body after the offset: it differs only in the two draw sites
(`address`,
`data`) and the source text of the two width assertions. `ldstBody l1 l2 msgS msgZ …` is that body,
copied verbatim
from the model; `imm_eq` and `reg_eq` show the two execute functions are it, by `rfl`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open signal option exception arm_acc_type
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IsaWitness.Std.LdstKit

/-- The shared execute body (model text; `l1 l2` the draw sites, `msgS msgZ` the assertion texts).
  -/
def ldstBody (l1 l2 : Nat) (msgS msgZ : String) (datasize : Nat) (memop : MemOp) (n : Nat)
    (nontemporal : Bool)
    (offset : (BitVec 64)) (postindex : Bool) (regsize : Nat) (rt_unknown : Bool) (is_signed : Bool)
        (t : Nat)
    (tagchecked : Bool) (wb_unknown : Bool) (wback : Bool) : SailM Unit := do
  let address ← (( do (undefined_bitvector_at (← occLabel l1) 64) ) : SailM (BitVec 64) )
  let data ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel l2)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let w__0 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  let privileged : Bool := (w__0.EL != EL0)
  let accdesc ← (( do (CreateAccDescGPR memop nontemporal privileged tagchecked) ) : SailM
    AccessDescriptor )
  let address ← (( do
    if ((n == 31) : Bool)
    then
      (do
        if ((bne memop MemOp.MemOp_PREFETCH) : Bool)
        then
          (do
            (CheckSPAlignment ()))
        else (pure (()))
        (SP_read ()))
    else
      (do
        (X_read n 64)) ) : SailM (BitVec 64) )
  let address : (BitVec 64) :=
    if ((! postindex) : Bool)
    then (address + offset)
    else address
  match memop with
  | .MemOp_STORE =>
    (do
      let data ← (( do
        if (rt_unknown : Bool)
        then
          (do
            ((Sail.BitVec.castWidth ) <$> (__UNKNOWN_bits datasize)))
        else
          (do
            ((Sail.BitVec.castWidth ) <$> (X_read t datasize))) ) : SailM (BitVec datasize) )
      let _ : Unit :=
        if ((! wback) : Bool)
        then (AArch64_SetLSInstructionSyndrome (Int.ediv datasize 8) false t (regsize == 64) false)
        else ()
      (Mem_set address (Sail.Int.toNatChecked ((Int.ediv datasize 8))) accdesc
        (Sail.BitVec.castWidth data)))
  | .MemOp_LOAD =>
    (do
      let _ : Unit :=
        if ((! wback) : Bool)
        then
          (AArch64_SetLSInstructionSyndrome (Int.ediv datasize 8) is_signed t (regsize == 64) false)
        else ()
      let data ← (( do
        ((Sail.BitVec.castWidth ) <$> ((Mem_read address
          (Sail.Int.toNatChecked ((Int.ediv datasize 8))) accdesc))) ) : SailM (BitVec datasize) )
      if (is_signed : Bool)
      then
        (do
          ArmFull.assert ((datasize >b 0) && (regsize ≥b datasize)) msgS
          (X_set t regsize (Sail.BitVec.castWidth (sign_extend data regsize))))
      else
        (do
          ArmFull.assert ((datasize ≥b 0) && (regsize ≥b datasize)) msgZ
          (X_set t regsize (Sail.BitVec.castWidth (Sail.BitVec.zeroExtend data regsize)))))
  | .MemOp_PREFETCH =>
    (do
      (Prefetch address (integer_subrange t 4 0)))
  if (wback : Bool)
  then
    (do
      let address ← (( do
        if (wb_unknown : Bool)
        then
          (do
            (__UNKNOWN_bits 64))
        else
          (let address : (BitVec 64) :=
            if (postindex : Bool)
            then (address + offset)
            else address
          (pure (address))) ) : SailM (BitVec 64) )
      if ((n == 31) : Bool)
      then
        (do
          (SP_set address))
      else
        (do
          (X_set n 64 address)))
  else (pure (()))
  let w__6 ← (( do readReg Register.SPESampleInFlight ) : SailM Bool )
  if (w__6 : Bool)
  then
    (do
      (SPESampleGeneralPurposeLoadStore ()))
  else (pure (()))



def immMsgS : String := "sail-inputs/15-instrs64.sail:32855.72-32855.73"
def immMsgZ : String := "sail-inputs/15-instrs64.sail:32858.73-32858.74"
def regMsgS : String := "sail-inputs/15-instrs64.sail:35245.72-35245.73"
def regMsgZ : String := "sail-inputs/15-instrs64.sail:35248.73-35248.74"

theorem imm_eq (datasize : Nat) (memop : MemOp) (n : Nat) (nontemporal : Bool) (offset : BitVec 64)
    (postindex : Bool) (regsize : Nat) (rt_unknown is_signed : Bool) (t : Nat) (tagchecked
        wb_unknown wback : Bool) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx datasize memop n
        nontemporal offset
      postindex regsize rt_unknown is_signed t tagchecked wb_unknown wback =
    ldstBody 4463 4464 immMsgS immMsgZ datasize memop n nontemporal offset postindex regsize
        rt_unknown is_signed t
      tagchecked wb_unknown wback := rfl

theorem reg_eq (datasize : Nat) (extend_type : ExtendType) (m : Nat) (memop : MemOp) (n : Nat)
    (nontemporal : Bool)
    (postindex : Bool) (regsize : Nat) (rt_unknown : Bool) (shift : Nat) (is_signed : Bool) (t :
        Nat)
    (tagchecked wb_unknown wback : Bool) :
    execute_aarch64_instrs_memory_single_general_register datasize extend_type m memop n nontemporal
        postindex
      regsize rt_unknown shift is_signed t tagchecked wb_unknown wback =
    (ExtendReg m extend_type shift 64 >>= fun offset =>
      ldstBody 4546 4547 regMsgS regMsgZ datasize memop n nontemporal offset postindex regsize
          rt_unknown is_signed t
        tagchecked wb_unknown wback) := rfl

end IsaWitness.Std.LdstKit
