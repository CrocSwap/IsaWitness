/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.Ordered

@[expose] public section

/-!
# LOAD/STORE kit: LSE Atomics (`CAS*`, `LDADD*`..`LDUMIN*`, `SWP*`)

Provides:
* `casSingleProg` / `casSingle_run`: single-register compare-and-swap (`CAS`, `CASB`, `CASH`, all acq/rel variants).
* `atomicLdProg` / `atomicLd_run`: atomic load/store arithmetic & logical (`LDADD*`, `LDCLR*`, `LDEOR*`, `LDSET*`,
  `LDSMAX*`, `LDSMIN*`, `LDUMAX*`, `LDUMIN*`, plus `ST*` when `Rt = 31`).
* `swpSingleProg` / `swpSingle_run`: atomic swap (`SWP`, `SWPB`, `SWPH`, all acq/rel variants).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

def atomicArBit (acquire release : Bool) : BitVec 1 :=
  if acquire || release then 1#1 else 0#1

/-! ## Compare-and-Swap (`CAS`, `CASB`, `CASH`) -/

def casSingleProg (acquire release : Bool) (dsz regsize : Nat) (Rn Rs Rt : BitVec 5) : Prog :=
  .bump 4027 <|
  accAtomicOpProg .MemAtomicOp_CAS acquire release (Rn.toNat != 31) fun acc =>
  .peek (storeData dsz Rs) fun cmpVal =>
  .peek (storeData dsz Rt) fun newVal =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.atomic addr cmpVal newVal acc)) fun d =>
    setX Rs (loadVal dsz regsize false d)
      (speExtendedTail (atomicArBit acquire release) 0#1 1#1 true)

/-! ## Atomic Load/Store Ops (`LDADD*`, `LDCLR*`, `LDEOR*`, `LDSET*`, `LDSMAX*`, `LDSMIN*`, `LDUMAX*`, `LDUMIN*`) -/

def atomicLdProg (acquire release isLoad : Bool) (op : MemAtomicOp) (dsz regsize : Nat)
    (Rn Rs Rt : BitVec 5) : Prog :=
  .bump 4367 <|
  accAtomicOpProg op acquire release (Rn.toNat != 31) fun acc =>
  .peek (storeData dsz Rs) fun val =>
  baseProg Rn fun addr =>
  .choose 6 (.bits dsz) fun cmpVal =>
  .call (fun _ => .mem (.atomic addr cmpVal val acc)) fun d =>
    (if (Rt.toNat != 31 : Bool) then
      setX Rt (loadVal dsz regsize false d)
        (speExtendedTail (atomicArBit acquire release) 0#1 1#1 isLoad)
     else
      speExtendedTail (atomicArBit acquire release) 0#1 1#1 isLoad)

/-! ## Atomic Swap (`SWP`, `SWPB`, `SWPH`) -/

def swpSingleProg (acquire release : Bool) (dsz regsize : Nat) (Rn Rs Rt : BitVec 5) : Prog :=
  .bump 5017 <|
  accAtomicOpProg .MemAtomicOp_SWP acquire release (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  .peek (storeData dsz Rs) fun storeVal =>
  .choose 6 (.bits dsz) fun cmpVal =>
  .call (fun _ => .mem (.atomic addr cmpVal storeVal acc)) fun d =>
    setX Rt (loadVal dsz regsize false d)
      (speExtendedTail (atomicArBit acquire release) 0#1 1#1 true)

end
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit

/-- Kit-level atomic operation tag (keeps `MemAtomicOp_*` out of `Forms/`). -/
inductive AtomicOp where
  | add | clr | eor | set | smax | smin | umax | umin

def AtomicOp.toMem : AtomicOp → ArmFull.MemAtomicOp
  | .add  => .MemAtomicOp_ADD
  | .clr  => .MemAtomicOp_BIC
  | .eor  => .MemAtomicOp_EOR
  | .set  => .MemAtomicOp_ORR
  | .smax => .MemAtomicOp_SMAX
  | .smin => .MemAtomicOp_SMIN
  | .umax => .MemAtomicOp_UMAX
  | .umin => .MemAtomicOp_UMIN

end IsaWitness.Std.LdstKit
