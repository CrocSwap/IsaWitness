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

private theorem wide_readback {t : State}
    (hc : cfgAt t 4092#64 = some wCfg)
    (hm : t.mem = ((st false).mem.insert 0x20ffc 0xab#8).insert 0x20ffd 0xcd#8) :
    el0ReadByte? t 4092#64 = some 0xab#8 := by
  have me : memOf t = fun a => if a == 0x20ffd then 0xcd#8 else if a == 0x20ffc then 0xab#8 else memOf (st false) a := by
    funext a
    unfold memOf
    rw [hm, Std.ExtHashMap.getD_insert, Std.ExtHashMap.getD_insert]
    simp only [beq_iff_eq, eq_comm (a := a)]
  have ht : okResult (translate wCfg (memOf t) {fetch := false, read := true, write := false, aligned := true} 4092#64) =
      some (0x20ffc, none) := by
    have h : (match okResult (translate wCfg (memOf t) {fetch := false, read := true, write := false, aligned := true} 4092#64) with
      | some (pa, none) => pa == 0x20ffc | _ => false) = true := by rw [me,memOf_st]; decide +kernel
    generalize okResult (translate wCfg (memOf t) {fetch := false, read := true, write := false, aligned := true} 4092#64) = o at h ⊢
    cases o with
    | none => cases h
    | some p =>
      obtain ⟨pa, u⟩ := p
      cases u with
      | some _ => cases h
      | none =>
        change (pa == 0x20ffc) = true at h
        rw [beq_iff_eq.mp h]
  unfold el0ReadByte?
  rw [hc]
  simp only [Option.bind_eq_bind,Option.bind_some,ht]
  change t.mem.get? 0x20ffc = _
  rw [hm]
  simp only [Std.ExtHashMap.get?_eq_getElem?,Std.ExtHashMap.getElem?_insert] <;> rfl

private theorem wide_readback2 {t : State}
    (hc : cfgAt t 4093#64 = some wCfg)
    (hm : t.mem = ((st false).mem.insert 0x20ffc 0xab#8).insert 0x20ffd 0xcd#8) :
    el0ReadByte? t 4093#64 = some 0xcd#8 := by
  have me : memOf t = fun a => if a == 0x20ffd then 0xcd#8 else if a == 0x20ffc then 0xab#8 else memOf (st false) a := by
    funext a
    unfold memOf
    rw [hm, Std.ExtHashMap.getD_insert, Std.ExtHashMap.getD_insert]
    simp only [beq_iff_eq, eq_comm (a := a)]
  have ht : okResult (translate wCfg (memOf t) {fetch := false, read := true, write := false, aligned := true} 4093#64) =
      some (0x20ffd, none) := by
    have h : (match okResult (translate wCfg (memOf t) {fetch := false, read := true, write := false, aligned := true} 4093#64) with
      | some (pa, none) => pa == 0x20ffd | _ => false) = true := by rw [me,memOf_st]; decide +kernel
    generalize okResult (translate wCfg (memOf t) {fetch := false, read := true, write := false, aligned := true} 4093#64) = o at h ⊢
    cases o with
    | none => cases h
    | some p =>
      obtain ⟨pa, u⟩ := p
      cases u with
      | some _ => cases h
      | none =>
        change (pa == 0x20ffd) = true at h
        rw [beq_iff_eq.mp h]
  unfold el0ReadByte?
  rw [hc]
  simp only [Option.bind_eq_bind,Option.bind_some,ht]
  change t.mem.get? 0x20ffd = _
  rw [hm]
  simp only [Std.ExtHashMap.get?_eq_getElem?,Std.ExtHashMap.getElem?_insert] <;> rfl

end IsaWitness.Chip.GB10.St1bRegistry.Pair
