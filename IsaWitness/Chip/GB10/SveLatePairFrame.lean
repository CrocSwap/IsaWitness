/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveWordImage
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Chip.GB10.SveFetchImage
public import IsaWitness.Chip.GB10.Ld1bBrEntrySat
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryMemory
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SveWordExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem late_pair_frame (x : Nat) :
    (st 0xa400a000).mem.get? x ≠ (st 0xe400e000).mem.get? x ↔
      x = 0x20001 ∨ x = 0x20003 := by
  rw [get?_st,get?_st]
  by_cases outer : ¬ (0x20000 ≤ x ∧ x < 0x20000 + 8)
  · let prior := lookupList [(0, tbl 0x1000), (0x1000, tbl 0x2000),
      (0x2000, tbl 0x3000), (0x3000, page 0x20000)] x
    have unchanged (v : BitVec 64) :
        applyGet false (fun _ => prior) (some (descUpd (0x20000,v))) x = prior :=
      applyGet_miss x (0x20000,v) prior outer
    have same : lookupList (descs 0xa400a000) x = lookupList (descs 0xe400e000) x :=
      (unchanged 0xa400a000).trans (unchanged 0xe400e000).symm
    exact iff_of_false (fun diff => diff same) (by omega)
  have h : x = 0x20000 ∨ x = 0x20001 ∨ x = 0x20002 ∨ x = 0x20003 ∨
      x = 0x20004 ∨ x = 0x20005 ∨ x = 0x20006 ∨ x = 0x20007 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end IsaWitness.Chip.GB10.SveWordExample
