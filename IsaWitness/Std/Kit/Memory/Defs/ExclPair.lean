/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.BigEndian
public import IsaWitness.Std.Kit.Memory.Internal.ExclStoreCU

@[expose] public section

/-!
# LOAD/STORE kit: Exclusive Pair Stores (`STXP`, `STLXP`)

Provides:
* `exclStorePairProg` / `exclStorePairProg_reads` / `exclStorePair_run`: exact execution of
  `execute_aarch64_instrs_memory_exclusive_pair` for `pair = true`, `MemOp_STORE`, `elsize ∈ {32, 64}`.
* `exclStorePairCUProg` / `exclStorePairCUProg_reads` / `exclStorePairCU_run`: `DATAOVERLAP`
  (`Rs = Rt ∨ Rs = Rt2`, site `1193`) + `BASEOVERLAP` (`Rs = Rn ∧ Rn ≠ 31`, site `1190`) + EOD.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.EodCases IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads IsaWitness.Std.LdstKit.ExclStoreCU IsaWitness.Std.LdstKit.BigEnd
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.ExclPair
noncomputable section

protected def exclArBit (acqrel : Bool) : BitVec 1 := if acqrel then 1#1 else 0#1

protected def dbytes (dsz : Nat) : Nat := Sail.Int.toNatChecked (Int.ediv dsz 8)

def exclStorePairTail (acqrel : Bool) (dsz : Nat) (Rs : BitVec 5)
    (acc : AccessDescriptor) (addr : BitVec 64) (d : BitVec dsz) : Prog :=
  .call (fun _ => .mem (.exclusivePass addr (ExclPair.dbytes dsz))) fun pass =>
    if pass then
      .call (fun _ => .mem (.write addr (ExclPair.dbytes dsz) acc (Sail.BitVec.castWidth d))) fun _ =>
      .choose 2887 (.bits 1) fun status =>
        setX Rs (Sail.BitVec.zeroExtend status 64)
          (speExtendedTail (ExclPair.exclArBit acqrel) 1#1 0#1 false)
    else
      speSetDataVATail addr
        (setX Rs (Sail.BitVec.zeroExtend 1#1 64)
          (speExtendedTail (ExclPair.exclArBit acqrel) 1#1 0#1 false))

/-- Exclusive pair store execution program (`STXP`/`STLXP`, `elsize ∈ {32, 64}`, `dsz = elsize * 2`). -/
def exclStorePairProg (acqrel : Bool) (elsz dsz : Nat) (rn_unknown rt_unknown : Bool)
    (Rn Rs Rt Rt2 : BitVec 5) : Prog :=
  .bump 4433 <| .bump 4434 <|
  accExLDSTProg .MemOp_STORE acqrel (Rn.toNat != 31) fun acc =>
  exclBaseProg Rn rn_unknown fun addr =>
  if rt_unknown then
    .choose 6 (.bits dsz) fun d => exclStorePairTail acqrel dsz Rs acc addr d
  else
    .peek (storeData elsz Rt) fun el1 =>
    .peek (storeData elsz Rt2) fun el2 =>
    bigEndProg fun be =>
      let d : BitVec dsz := if be then Sail.BitVec.castWidth (el1 +++ el2) else Sail.BitVec.castWidth (el2 +++ el1)
      exclStorePairTail acqrel dsz Rs acc addr d

/-- `DATAOVERLAP` (`Rs = Rt ∨ Rs = Rt2`, site `1193`) + `BASEOVERLAP` (`Rs = Rn ∧ Rn ≠ 31`, site `1190`) + EOD. -/
def exclStorePairCUProg (bti : Bool) (acqrel : Bool) (elsz : Nat) (Rn Rs Rt Rt2 : BitVec 5) : Prog :=
  cuStep 1193 ((Rs.toNat == Rt.toNat) || (Rs.toNat == Rt2.toNat)) bti fun rt_unk =>
  cuStep 1190 ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31)) bti fun rn_unk =>
    eodW bti (exclStorePairProg acqrel elsz (elsz * 2) rn_unk rt_unk Rn Rs Rt Rt2)

end
end IsaWitness.Std.LdstKit.ExclPair
