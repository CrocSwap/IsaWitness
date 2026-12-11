/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Memory.Internal.AtomicReads
public import IsaWitness.Std.Kit.FeatureProgram

@[expose] public section

/-!
# LOAD/STORE kit: Unscaled Ordered / RCpc (`LDAPUR*`, `STLUR*`)

Covers `execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl` with
`postindex = false`, `wback = false`, `rt_unknown = false`, `wb_unknown = false`:
* `ldapurLoadProg` / `ldapurLoad_run` / `ldapurLoadProg_reads` (`LDAPUR`, `LDAPURB`, `LDAPURH`, `LDAPURSB`, `LDAPURSH`, `LDAPURSW`)
* `stlurStoreProg` / `stlurStore_run` / `stlurStoreProg_reads` (`STLUR`, `STLURB`, `STLURH`)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.OrderedUnscaled
noncomputable section

def unscaledReads : List Loc := .bBitVec_8 .SPESampleSubclass :: ldstReads

/-! ## `LDAPUR*` Loads -/

def ldapurLoadProg (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64) : Prog :=
  .bump 4398 <| .bump 4399 <| .bump 4400 <|
  accLDAcqPCProg (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.read (addr + offset) (dbytes dsz) acc)) fun d =>
    setX Rt (loadVal dsz regsize signed (Sail.BitVec.castWidth d)) speTail

/-! ## `STLUR*` Stores -/

def stlurStoreProg (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) : Prog :=
  .bump 4398 <| .bump 4399 <| .bump 4400 <|
  accAcqRelProg .MemOp_STORE (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  .peek (storeData dsz Rt) fun d =>
  .call (fun _ => .mem (.write (addr + offset) (dbytes dsz) acc (Sail.BitVec.castWidth d))) fun _ =>
    speTail

end
end IsaWitness.Std.LdstKit.OrderedUnscaled
