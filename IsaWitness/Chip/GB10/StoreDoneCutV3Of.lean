/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.StoreDoneCutSat
public import IsaWitness.Std.Cycle.Proof.TypedBytesDoneV3
import all IsaWitness.Chip.GB10.TypedWriteEventsSat
import all IsaWitness.Chip.GB10.S3StoreOkSat

/-! # A46 helper: the V3 store cut on the mapped GB10 fixture, generic in the store state

`store_cutV3_of`: from `ExecInvW [] s1 s`, a `WriteReady` eight-byte store at `s`, and its mapping premises and
run, the full V3 cut. Only the fixture invariants (`witFp`, `wbHost`, `mappedWB`) are instantiated here. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak.TypedMem
namespace IsaWitness.Chip.GB10.S3StoreOkSat
set_option autoImplicit false
open IsaWitness.Std.Leak

private theorem store_cutV3_of {s t : State} {acc : AccessDescriptor} {w : BitVec (8 * 8)}
    (inv : ExecInvW [] (MappedRW.st false) s) (hW : WriteReady s 0#64 acc 8 false false)
    (hinj : El0PAInjOn s (fun y => y.toNat ∈ (List.range 8).map ((0#64 : BitVec 64).toNat + ·)))
    (hdis : DescDisjoint s)
    (ok : (Mem.Call.writePO 0#64 8 acc false false w).run s = .ok () t) :
    MemFaultCutV3 s t [(true, 0#64, 8)] (accBytes [(true, 0#64, 8)]).length
      (byteWrites 0#64 (w.cast (Nat.mul_comm 8 8)) 8) :=
  (memStore_doneCutV3 witFp rfl MappedRW.dataBacked MappedRW.memPremises wbHost mappedWB
    hW hinj hdis (by decide) (.inl ok) inv).2

end IsaWitness.Chip.GB10.S3StoreOkSat
