/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.Ordered
public import IsaWitness.Std.Kit.Memory.Internal.AtomicReads
public import IsaWitness.Std.Kit.LoadStore.WbDecode

@[expose] public section

/-!
# LOAD/STORE kit: Ordered / RCpc Writeback (`LDAPR_writeback`, `STLR_writeback`)

Provides:
* `rcpcLoadWBProg` / `rcpcLoadWBProg_reads` / `rcpcLoadWB_run`: `execute_aarch64_instrs_memory_ordered_rcpc`
  with symbolic `wback` / `wb_unknown` and `offset`.
* `orderedStoreWBProg` / `orderedStoreWBProg_reads` / `orderedStoreWB_run`: `execute_aarch64_instrs_memory_ordered`
  for `MemOp_STORE`, `limitedordered = false`, `wback = true`, symbolic `rt_unknown` and negative `offset`.
* `wbOverlapLD_reads_ar` / `wbOverlapST_reads_ar` / `wbDecodeLD2_run`: `EodCases`-ready overlap decode wrappers
  over `AtomicReads.ldstReads`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.Mem IsaWitness.Std.EodCases IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.OrderedWB
noncomputable section

protected def dbytes (dsz : Nat) : Nat := Sail.Int.toNatChecked (Int.ediv dsz 8)

/-! ## `LDAPR` (post-index writeback) -/

def rcpcWbTail (Rn : BitVec 5) (wb wbU : Bool) (newAddr : BitVec 64) : Prog :=
  let spe := speExtendedTail 1#1 0#1 0#1 true
  if wb then
    if wbU then .choose 6 (.bits (Sail.Int.toNatChecked ((64 : Nat) : Int))) fun v =>
      setBase Rn (Sail.BitVec.castWidth v) spe
    else setBase Rn newAddr spe
  else spe

def rcpcLoadWBProg (dsz regsize offset : Nat) (Rn Rt : BitVec 5) (wb wbU : Bool) : Prog :=
  .bump 4397 <|
  accLDAcqPCProg true fun acc =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.read addr (OrderedWB.dbytes dsz) acc)) fun d =>
    setX Rt (loadVal dsz regsize false (Sail.BitVec.castWidth d))
      (rcpcWbTail Rn wb wbU (BitVec.addInt addr offset))

/-! ## `STLR` (pre-index writeback) -/

def orderedStoreWBProg (dsz : Nat) (offset : Int) (Rn Rt : BitVec 5) (rtU : Bool) : Prog :=
  .bump 4430 <| .bump 4431 <| .bump 4432 <|
  accAcqRelProg .MemOp_STORE true fun acc =>
  baseProg Rn fun base =>
  let addr := BitVec.addInt base offset
  (if rtU then .choose 6 (.bits (Sail.Int.toNatChecked (dsz : Int))) fun v =>
      .call (fun _ => .mem (.write addr (OrderedWB.dbytes dsz) acc (Sail.BitVec.castWidth (Sail.BitVec.castWidth v : BitVec dsz)))) fun _ =>
        setBase Rn addr (speExtendedTail 1#1 0#1 0#1 false)
   else .peek (storeData dsz Rt) fun d =>
      .call (fun _ => .mem (.write addr (OrderedWB.dbytes dsz) acc (Sail.BitVec.castWidth d))) fun _ =>
        setBase Rn addr (speExtendedTail 1#1 0#1 0#1 false))

end
end IsaWitness.Std.LdstKit.OrderedWB
