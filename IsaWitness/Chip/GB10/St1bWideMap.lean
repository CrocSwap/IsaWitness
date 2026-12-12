/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveStoreFaultSat
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveCrossMapping
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
public import IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Arch.Fetch.FetchReadAgree

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.St1bRegistry.Pair
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Leak.Sve IsaWitness.Std.Forms.Sve.Bytes

variable {s u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}

private theorem wrAdjacent : okResult (translate wCfg (fun a => if a == 0x20ffc then 0xab#8 else memOf (st false) a) wrAccess 4093#64) =
    some (0x20ffd, none) := by
  have h : (match okResult (translate wCfg (fun a => if a == 0x20ffc then 0xab#8 else memOf (st false) a) wrAccess 4093#64) with
    | some (pa, none) => pa == 0x20ffd | _ => false) = true := by rw [memOf_st]; decide +kernel
  generalize okResult (translate wCfg (fun a => if a == 0x20ffc then 0xab#8 else memOf (st false) a) wrAccess 4093#64) = o at h ⊢
  cases o with
  | none => cases h
  | some p =>
    obtain ⟨pa, u⟩ := p
    cases u with
    | some _ => cases h
    | none =>
      change (pa == 0x20ffd) = true at h
      rw [beq_iff_eq.mp h]

end IsaWitness.Chip.GB10.St1bRegistry.Pair
