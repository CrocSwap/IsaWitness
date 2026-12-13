/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Effects

@[expose] public section

/-! # LOAD/STORE kit: PC-relative literal loads

`execute_aarch64_instrs_memory_literal_general` for a general-register load (LDR, LDRSW literal):
the address is
`PC + offset`, one draw (4462), the access descriptor, the read of `n` bytes, the register write
(`X_set t 64` of the
sign-extended value, or `X_set t (8n)`), and the SPE tail. No base register, no alignment check, no
writeback. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
noncomputable section

/-- The value written to `X[t]`: sign-extended (LDRSW) or zero-extended. -/
def litVal (n : Nat) (signed : Bool) (d : BitVec (n * 8)) : BitVec 64 :=
  if signed then sign_extend d 64 else Sail.BitVec.zeroExtend d 64

/-- A literal load of `n` bytes into `X[t]`. -/
def litProg (n : Nat) (signed : Bool) (Rt : BitVec 5) (offset : BitVec 64) : Prog :=
  .peek (fun r => r._PC) fun pc =>
  .bump 4462 <|
  accGPRProg .MemOp_LOAD false false false fun acc =>
  .call (fun _ => .mem (.read (pc + offset) n acc)) fun d =>
    setX Rt (litVal n signed d) speTail

end

end IsaWitness.Std.LdstKit

