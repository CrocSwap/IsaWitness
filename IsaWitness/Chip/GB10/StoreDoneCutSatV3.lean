/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.StoreDoneCutV3Of
import all IsaWitness.Chip.GB10.StoreDoneCutV3Of
import all IsaWitness.Chip.GB10.StoreDoneCutSat
import all IsaWitness.Chip.GB10.TypedWriteEventsSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.SplitStoreInjective
import all IsaWitness.Chip.GB10.SplitStoreDisjoint

/-!
# A46: the actual GB10 store is a full V3 memory cut (D378 l6facts, modsys)

`store_done_cut_satV3`: the actual mapped eight-byte store of `store_done_cut_sat` (`writePO 0 8` on
`MappedRW.st false`) is the full-length `MemFaultCutV3 s t [(true, 0, 8)] 8 (byteWrites 0 v 8)`. The SVE-aware
data trace counts the same bytes. It goes through `TypedMem.memStore_doneCutV3` with the fixture invariant
`ExecInvW [] s1 s1`, the `WriteReady` of `StoreDoneCutSat`, and the mapped injectivity and descriptor separation.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak.TypedMem
namespace IsaWitness.Chip.GB10.S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
open IsaWitness.Std.Leak

public section

/-- **A46 `StoreDoneCutSatV3`**: the actual mapped GB10 eight-byte store, as a full V3 memory cut. -/
theorem store_done_cut_satV3 :
    ∃ (s t : State) (acc : AccessDescriptor),
      (Mem.Call.writePO 0#64 8 acc false false 0).run s = .ok () t ∧
      MemFaultCutV3 s t [(true, 0#64, 8)] (accBytes [(true, 0#64, 8)]).length
        (byteWrites 0#64 ((0 : BitVec (8 * 8)).cast (Nat.mul_comm 8 8)) 8) := by
  have width : SizeOK 8 := by unfold SizeOK; decide
  have q : inQuantity16 0#64 8 := inQuantity16_of (by decide) (by decide)
  have little := of_decide_eq_true (List.all_eq_true.mp MappedRW.little0 dacc.acctype
    (MappedRW.mem_accTypes dacc.acctype))
  obtain ⟨_, t, ok, _⟩ := memSet2_aligned_run (n := 8) false 0 scope store
    MappedRW.memPremises width (by decide) q little (hall true 8 (by decide)) rfl
  exact ⟨s1, t, dacc, ok, store_cutV3_of s1_inv writeReadyR (SplitStore.split_inj _) SplitStore.split_disjoint ok⟩

end

end IsaWitness.Chip.GB10.S3StoreOkSat
