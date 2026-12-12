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

private theorem assemble (u : BitVec 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 ((BitVec.setWidth 64 u) >>> 0)) <<< 0) |||
    (BitVec.setWidth 32 (BitVec.setWidth 8 ((BitVec.setWidth 64 u) >>> 8)) <<< 8) |||
    (BitVec.setWidth 32 (BitVec.setWidth 8 ((BitVec.setWidth 64 u) >>> 16)) <<< 16) |||
    (BitVec.setWidth 32 (BitVec.setWidth 8 ((BitVec.setWidth 64 u) >>> 24)) <<< 24) = u := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem instruction_bytes (u : BitVec 32) : Cycle.readWordLE (st u).mem 0x20000 = u := by
  simp only [Cycle.readWordLE, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, get?_st]
  have byte (x : BitVec 64) (b : Option (BitVec 8)) (j : Nat) (le : j < 4) :
      (applyGet false (fun _ => b) (some (descUpd (0x20000,x))) (0x20000 + j)).getD 0 = BitVec.setWidth 8 (x >>> (8*j)) := by
    change (if 0x20000 ≤ 0x20000 + j ∧ 0x20000 + j < 0x20000 + 8 then
      some (BitVec.ofNat 8 (x.toNat >>> (8 * (0x20000 + j - 0x20000)))) else b).getD 0 = _
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, Option.getD_some,
      ← BitVec.ofNat_toNat 8, BitVec.toNat_ushiftRight]
  have extract (j : Nat) (le : j < 4) :
      (lookupList (descs u) (0x20000 + j)).getD 0 = BitVec.setWidth 8 (BitVec.setWidth 64 u >>> (8*j)) := by
    let prior := lookupList [(0, tbl 0x1000), (0x1000, tbl 0x2000),
      (0x2000, tbl 0x3000), (0x3000, page 0x20000)] (0x20000 + j)
    change (applyGet false (fun _ => prior) (some (descUpd (0x20000,u.zeroExtend 64))) (0x20000 + j)).getD 0 = _
    exact byte _ _ j le
  have zero := extract 0 (by decide)
  rw [Nat.add_zero] at zero
  rw [zero,extract 1 (by decide),extract 2 (by decide),extract 3 (by decide)]
  simpa only [BitVec.shiftLeft_zero] using assemble u

end IsaWitness.Chip.GB10.SveWordExample
