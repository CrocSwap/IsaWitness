/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.Atomic128
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.ExclStoreCU
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section

/-!
# LOAD/STORE kit: Exclusive Pair Loads (`LDXP`, `LDAXP`)

Models `execute_aarch64_instrs_memory_exclusive_pair` for `pair = true`, `MemOp_LOAD`, `elsize ∈ {32, 64}`:
* `Unpredictable_LDPOVERLAP` (`Rt = Rt2`, site `1197`) before `__ArmCertEndOfDecode ()`.
* `sz = 1` (`datasize = 128`) with `rt_unknown = true`: `.call (fun _ => .defect .ldxpOverlap128)` (`ModelDefect`).
* `sz = 0` (`elsize = 32`) with `rt_unknown = false`: `Mem_read addr 8 acc` + `BigEndian` (`bigEndProg`, using
  `setExcl_bigEndCfg` + `UserView.memRead_readCfg`).
* `sz = 1` (`elsize = 64`) with `rt_unknown = false`: alignment check via `.exc (.alignmentAbort addr acc)` when
  `!IsAligned__1 addr 16`, then two 8-byte `Mem_read`s.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.Mem IsaWitness.Std.EodCases IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads IsaWitness.Std.LdstKit.BigEnd
open IsaWitness.Std.LdstKit.Atomic128 IsaWitness.Std.LdstKit.ExclStoreCU
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.ExclPairLoad
noncomputable section

/-- `LDPOVERLAP` (`Rt = Rt2`, site `1197`) + `__ArmCertEndOfDecode ()` + `exclLoadPairProg`. -/
def exclLoadPairCUProg (bti : Bool) (acqrel : Bool) (elsz : Nat) (Rn Rt Rt2 : BitVec 5) : Prog :=
  cuStep 1197 (Rt.toNat == Rt2.toNat) bti fun rt_unk =>
    eodW bti (exclLoadPairProg acqrel elsz rt_unk Rn Rt Rt2)

end
end IsaWitness.Std.LdstKit.ExclPairLoad
