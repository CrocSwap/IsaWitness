/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.TypedWriteEventsSat
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Chip.GB10.S3StoreByteCrossValueSat
import all IsaWitness.Chip.GB10.S3StoreByteCrossValueSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import IsaWitness.Std.Arch.Translate.Internal.Facts
import all IsaWitness.Chip.GB10.SplitStoreScope
import all IsaWitness.Chip.GB10.SplitStoreLanes
import all IsaWitness.Chip.GB10.SplitStoreHigh
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.SplitStore
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.SplitStore
open S3StoreOkSat S3StoreByteCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

open IsaWitness.Std.Leak

open IsaWitness.Std.Leak.TypedMem
/-- Only the low half emits a data event before the upper page faults. -/
private theorem lowTrace (x t : State) (lo : BitVec (8 * 8)) (fr : Frame s1 x)
    (ok : AArch64_MemSingle_set__1 0xff8#64 8 dacc true false lo x = .ok () t) :
    EventsPrefix x t ∧ dataVATraceV2 (eventDelta x t) = [(some 0xff8,8,true)] := by
  have a : TypedMem.Access 0xff8#64 8 dacc true :=
    .of_quantity d_el0 ⟨.inl rfl, scope.nonsecure, d_plain⟩ rfl (.inr (.inr (.inr (.inl rfl))))
      (by unfold inQuantity16; decide +kernel)
  refine single_write_trace 0xff8#64 8 dacc true false lo x t a ?_ ?_ ?_ ?_ ok
  · rw [fr.1]; exact MappedRW.noMTE2
  · rw [fr.1]; exact noTme s1_inv
  · rw [fr.1]; exact d_noSPE
  · intro u m ad hr hm
    exact a.walk_trace MappedRW.dataBacked s1_inv mappedWB
      (controls MappedRW.dataBacked s1_inv wbHost) true u m ad (hr.trans fr.1) (hm.trans fr.2.1)

end IsaWitness.Chip.GB10.SplitStore
