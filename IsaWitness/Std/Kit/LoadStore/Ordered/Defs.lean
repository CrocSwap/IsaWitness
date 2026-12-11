/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.Single
public import IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0

@[expose] public section

/-!
# LOAD/STORE kit: Ordered (`LDAR*`, `STLR*`, `LDLAR*`, `STLLR*`) and RCpc (`LDAPR*`)

Provides:
* `speExtendedTail` / `speExtendedTail_run`: shared SPE profiling tail for Ordered, RCpc, LSE Atomics, and Exclusives.
* `baseProg_run`: shared base-address (`SP` + `CheckSPAlignment` when `Rn = 31`, else `X[Rn]`) proof helper.
* `orderedLoadProg` / `orderedLoad_run`: all 6 ordered/LOR load forms (`LDAR`, `LDARB`, `LDARH`, `LDLAR`, `LDLARB`, `LDLARH`).
* `orderedStoreProg` / `orderedStore_run`: all 6 ordered/LOR store forms (`STLR`, `STLRB`, `STLRH`, `STLLR`, `STLLRB`, `STLLRH`).
* `rcpcLoadProg` / `rcpcLoad_run`: all 3 RCpc load forms (`LDAPR`, `LDAPRB`, `LDAPRH`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

/-- Shared SPE extended load/store tail (`SPESampleExtendedLoadStore`). -/
def speExtendedTail (ar excl at' : BitVec 1) (isLoad : Bool) : Prog :=
  .test (fun s => Register.SPESampleInFlight.get s.regs)
    (.call (fun _ => .profile (.speSampleExtendedLoadStore ar excl at' isLoad)) fun _ => .done)
    .done

/-! ## Ordered / LOR Loads (`LDAR`, `LDARB`, `LDARH`, `LDLAR`, `LDLARB`, `LDLARH`) -/

def orderedLoadProg (dsz regsize : Nat) (limitedordered : Bool) (Rn Rt : BitVec 5) : Prog :=
  .bump 4430 <| .bump 4431 <| .bump 4432 <|
  (if limitedordered then accLORProg .MemOp_LOAD (Rn.toNat != 31)
   else accAcqRelProg .MemOp_LOAD (Rn.toNat != 31)) fun acc =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.read addr (dbytes dsz) acc)) fun d =>
    setX Rt (loadVal dsz regsize false (Sail.BitVec.castWidth d))
      (speExtendedTail 1#1 0#1 0#1 true)

/-! ## Ordered / LOR Stores (`STLR`, `STLRB`, `STLRH`, `STLLR`, `STLLRB`, `STLLRH`) -/

def orderedStoreProg (dsz : Nat) (limitedordered : Bool) (Rn Rt : BitVec 5) (offset : Int) : Prog :=
  .bump 4430 <| .bump 4431 <| .bump 4432 <|
  (if limitedordered then accLORProg .MemOp_STORE (Rn.toNat != 31)
   else accAcqRelProg .MemOp_STORE (Rn.toNat != 31)) fun acc =>
  baseProg Rn fun addr =>
  .peek (storeData dsz Rt) fun d =>
  .call (fun _ => .mem (.write (BitVec.addInt addr offset) (dbytes dsz) acc (Sail.BitVec.castWidth d))) fun _ =>
    speExtendedTail 1#1 0#1 0#1 false

/-! ## RCpc Loads (`LDAPR`, `LDAPRB`, `LDAPRH`) -/

def rcpcLoadProg (dsz regsize : Nat) (Rn Rt : BitVec 5) : Prog :=
  .bump 4397 <|
  accLDAcqPCProg (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.read addr (dbytes dsz) acc)) fun d =>
    setX Rt (loadVal dsz regsize false (Sail.BitVec.castWidth d))
      (speExtendedTail 1#1 0#1 0#1 true)

end
end IsaWitness.Std.LdstKit
