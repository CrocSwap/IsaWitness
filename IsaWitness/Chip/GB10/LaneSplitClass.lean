/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.LaneSplitBody
import all IsaWitness.Chip.GB10.LaneSplitBody
import all IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.LaneSplitImage
import all IsaWitness.Chip.GB10.LaneSplitImage
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import IsaWitness.Std.Cycle.Proof.S4Fetch

public import IsaWitness.Chip.GB10.LaneSplitRam
import all IsaWitness.Chip.GB10.LaneSplitRam
import all IsaWitness.Chip.GB10.LaneSplitBaseRead
import all IsaWitness.Chip.GB10.LaneSplitScope
import all IsaWitness.Std.Arch.Memory.Internal.MemReadCross
public import IsaWitness.Chip.GB10.LaneSplitFetch
import all IsaWitness.Chip.GB10.LaneSplitFetch
import all IsaWitness.Std.Cycle.Proof.S7Complete
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1800000


private def isLd : Form → Bool
  | .«ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb» => true
  | _ => false

private theorem ld_eq (f : Form) (h : isLd f = true) : f = Ld2Lane.form := by
  cases f <;> first | rfl | cases h

public theorem classLd : Cycle.classifyForm word = some Ld2Lane.form := by
  have h : (Cycle.classifyForm word).any isLd = true := by decide +kernel
  cases he : Cycle.classifyForm word <;> rw [he] at h
  case none => contradiction
  case some f => exact congrArg some (ld_eq f h)

end IsaWitness.Chip.GB10.LaneSplit

