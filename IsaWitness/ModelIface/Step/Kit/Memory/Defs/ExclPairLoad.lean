/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.Atomic128
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.ExclStoreCU
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# LOAD/STORE kit: Exclusive Pair Loads (`LDXP`, `LDAXP`)

Models `execute_aarch64_instrs_memory_exclusive_pair` for `pair = true`, `MemOp_LOAD`, `elsize ∈
    {32, 64}`:
* `Unpredictable_LDPOVERLAP` (`Rt = Rt2`, site `1197`) before `__ArmCertEndOfDecode ()`.
* `sz = 1` (`datasize = 128`) with `rt_unknown = true`: `.call (fun _ => .defect .ldxpOverlap128)`
    (`ModelDefect`).
* `sz = 0` (`elsize = 32`) with `rt_unknown = false`: `Mem_read addr 8 acc` + `BigEndian`
    (`bigEndProg`, using
  `setExcl_bigEndCfg` + `UserView.memRead_readCfg`).
* `sz = 1` (`elsize = 64`) with `rt_unknown = false`: alignment check via `.exc
    (.alignmentAbort addr acc)` when
  `!IsAligned__1 addr 16`, then two 8-byte `Mem_read`s.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.Mem IsaWitness.Std.EodCases
    IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads IsaWitness.Std.LdstKit.BigEnd
open IsaWitness.Std.LdstKit.Atomic128 IsaWitness.Std.LdstKit.ExclStoreCU
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.ExclPairLoad
noncomputable section

protected def exclArBit (acqrel : Bool) : BitVec 1 := if acqrel then 1#1 else 0#1

protected def dbytes (dsz : Nat) : Nat := Sail.Int.toNatChecked (Int.ediv dsz 8)

/-- Exclusive pair load execution program (`LDXP`/`LDAXP`, `elsz ∈ {32, 64}`). -/
def exclLoadPairProg (acqrel : Bool) (elsz : Nat) (rt_unknown : Bool) (Rn Rt Rt2 : BitVec 5) : Prog
    :=
  let spe := speExtendedTail (ExclPairLoad.exclArBit acqrel) 1#1 0#1 true
  .bump 4433 <| .bump 4434 <|
  accExLDSTProg .MemOp_LOAD acqrel (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.setExclusive addr (ExclPairLoad.dbytes (elsz * 2)))) fun _ =>
  if rt_unknown then
    if elsz = 32 then
      .choose 6 (.bits 64) fun v => setX Rt v spe
    else
      .call (fun _ => .defect .ldxpOverlap128) fun _ => .done
  else
    if elsz = 32 then
      .call (fun _ => .mem (.read addr 8 acc)) fun data =>
      bigEndProg fun be =>
      if be then
        setX Rt (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb data 63 32) 64)
          (setX Rt2 (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb data 31 0) 64) spe)
      else
        setX Rt (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb data 31 0) 64)
          (setX Rt2 (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb data 63 32) 64) spe)
    else
      let reads64 : Prog :=
        .call (fun _ => .mem (.read (BitVec.addInt addr 0) 8 acc)) fun w13 =>
        setX Rt w13
          (.call (fun _ => .mem (.read (BitVec.addInt addr 8) 8 acc)) fun w14 =>
            setX Rt2 w14 spe)
      if !(IsAligned__1 addr 16) then
        .call (fun _ => .exc (.alignmentAbort addr acc)) fun _ => reads64
      else
        reads64

/-- `LDPOVERLAP` (`Rt = Rt2`, site `1197`) + `__ArmCertEndOfDecode ()` + `exclLoadPairProg`. -/
def exclLoadPairCUProg (bti : Bool) (acqrel : Bool) (elsz : Nat) (Rn Rt Rt2 : BitVec 5) : Prog :=
  cuStep 1197 (Rt.toNat == Rt2.toNat) bti fun rt_unk =>
    eodW bti (exclLoadPairProg acqrel elsz rt_unk Rn Rt Rt2)

end
end IsaWitness.Std.LdstKit.ExclPairLoad
