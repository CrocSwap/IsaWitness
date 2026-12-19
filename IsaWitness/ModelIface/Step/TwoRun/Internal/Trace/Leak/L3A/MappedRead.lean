/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreOrd

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open IsaWitness.Std.Mem.Store


private def checkRead (q : BitVec 64) : Bool :=
  match cfgAt start q with
  | none => false
  | some c =>
    match okResult (translate c (fun a => (lookup a).getD 0)
        { fetch := false, read := true, write := false, aligned := true } q) with
    | some (pa, none) => lookup pa == some 0
    | _ => false

private theorem checks :
    (List.range 8).all (fun i => checkRead (BitVec.ofNat 64 i)) = true := by decide +kernel

theorem read_zero {i : Nat} (hi : i < 8) {b : BitVec 8}
    (h : el0ReadByte? start (BitVec.ofNat 64 i) = some b) : 0 = b := by
  have hc := List.all_eq_true.mp checks i (List.mem_range.mpr hi)
  unfold checkRead at hc
  unfold el0ReadByte? at h
  rw [start_mem] at h
  split at hc
  · cases hc
  · rename_i c e
    rw [e] at h
    simp only [bind, Option.bind] at h
    split at hc
    · rename_i pa eq
      rw [eq] at h
      simp only [applyUpdate, start_get, beq_iff_eq.mp hc] at h
      unfold need at h
      split at h <;> simp_all only [reduceCtorEq,
        Option.some.injEq]
    · cases hc

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
