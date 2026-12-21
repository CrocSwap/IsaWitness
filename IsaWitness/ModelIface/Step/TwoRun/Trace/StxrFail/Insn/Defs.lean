/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak.StxrFail
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option maxRecDepth 4096
set_option autoImplicit false

/-- The tail of the STORE form after the monitor check (verbatim from the model source). -/
def stxrTail (acqrel : Bool) (datasize : Nat) (rs : Nat) (address : BitVec 64)
    (accdesc : AccessDescriptor) (data : BitVec datasize) (w__7 : Bool) : SailM Unit := do
  let status : (BitVec 1) := 1#1
  let status ← (( do
    if (w__7 : Bool)
    then
      (do
        (Mem_set address (Sail.Int.toNatChecked ((Int.ediv datasize 8))) accdesc
          (Sail.BitVec.castWidth data))
        (ExclusiveMonitorsStatus ()))
    else
      (do
        let w__9 ← (( do readReg Register.SPESampleInFlight ) : SailM Bool )
        if (w__9 : Bool) then (do (SPESetDataVirtualAddress address)) else (pure (()))
        (pure (status))) ) : SailM (BitVec 1) )
  (X_set rs 32 (Sail.BitVec.zeroExtend status 32))
  let w__15 ← readReg Register.SPESampleInFlight
  if w__15 = true then
    SPESampleExtendedLoadStore (if acqrel = true then 1#1 else 0#1) (1#1) (0#1)
      (MemOp.MemOp_STORE == MemOp.MemOp_LOAD)
  else pure ()

/-- The prelude of the STORE form of `execute_aarch64_instrs_memory_exclusive_single`, up to the
monitor check: it returns the address, the access descriptor and the data. Verbatim from the
model source. -/
def stxrPre (acqrel : Bool) (datasize n : Nat) (pair rn_unknown rt_unknown : Bool)
    (rt rt2 : Nat) (tagchecked : Bool) :
    SailM (BitVec 64 × AccessDescriptor × BitVec datasize) := do
  let _ ← (( do (undefined_bitvector_at (← occLabel 4435) 64) ) : SailM (BitVec 64) )
  let _ ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4436)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let accdesc ← (( do (CreateAccDescExLDST .MemOp_STORE acqrel tagchecked) ) :
    SailM AccessDescriptor )
  let address ← (( do
    if ((n == 31) : Bool)
    then (do (CheckSPAlignment ()); (SP_read ()))
    else (do if (rn_unknown : Bool) then (do (__UNKNOWN_bits 64)) else (do (X_read n 64))) ) :
    SailM (BitVec 64) )
  let data ← (( do
    if (rt_unknown : Bool)
    then (do ((Sail.BitVec.castWidth ) <$> (__UNKNOWN_bits datasize)))
    else
      (do
        if (pair : Bool)
        then
          (do
            ArmFull.assert (((Int.ediv datasize 2) == 8) || (((Int.ediv datasize 2) == 16) ||
              (((Int.ediv datasize 2) == 32) || ((Int.ediv datasize 2) == 64))))
              "sail-inputs/15-instrs64.sail:29382.135-29382.136"
            let el1 ← (( do ((Sail.BitVec.castWidth ) <$> (X_read rt
              (Sail.Int.toNatChecked ((Int.ediv datasize 2))))) ) : SailM (BitVec (datasize / 2)) )
            let el2 ← (( do ((Sail.BitVec.castWidth ) <$> (X_read rt2
              (Sail.Int.toNatChecked ((Int.ediv datasize 2))))) ) : SailM (BitVec (datasize / 2)) )
            let w__4 ← (( do (BigEndian accdesc.acctype) ) : SailM Bool )
            let w__5 : (BitVec datasize) :=
              if (w__4 : Bool)
              then (Sail.BitVec.castWidth (el1 +++ el2))
              else (Sail.BitVec.castWidth (el2 +++ el1))
            (pure ((w__5 : (BitVec datasize)))))
        else
          (do
            ArmFull.assert ((((datasize == 8) || (datasize == 16)) || (datasize == 32)) ||
              (datasize == 64)) "sail-inputs/15-instrs64.sail:29387.61-29387.62"
            ((Sail.BitVec.castWidth ) <$> (X_read rt datasize)))) ) : SailM (BitVec datasize) )
  pure (address, accdesc, data)

end IsaWitness.Std.Leak.StxrFail
