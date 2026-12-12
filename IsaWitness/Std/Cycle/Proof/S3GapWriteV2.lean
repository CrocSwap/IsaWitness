/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3ReleaseArgs
public import IsaWitness.Std.Cycle.Proof.S3StoreRelease
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3TakenQ

open Sail ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- Gap 5 for a single write. Every old case follows the original proof.
The extra SIMD release case uses the ordered store unless Sail selects
two halves, in which case it checks alignment before either transfer. -/
public theorem memWrite_runOK2_of_writeV2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {v : BitVec (n * 8)}
    (hq : WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u (.mem (.write va n acc v))) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set va n acc v u) := by
  by_cases old : PartTakenQ u (.mem (.write va n acc v))
  · exact memWrite_runOK2_of_premise hW ha64 hB hI
      (memWritePremise_of_writeQ_any hW ha64 hB hM hI v (writeQ_of hI old))
  obtain ⟨simd, rel, _, _, ex, _⟩ := (Stlur.delta (u := u) (a := acc) va v hq).mp old
  have q := Stlur.writeQV2_of (a := acc) (n := n) hI hq
  cases halves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8)
  · exact memWrite_runOK2_of_premise hW ha64 hB hI
      (Stlur.releaseNoHalves hB hM hI v q ex (by rw [rel, Bool.or_true]) halves)
  · simp only [Bool.and_eq_true, beq_iff_eq] at halves
    obtain ⟨⟨_, rfl⟩, al⟩ := halves
    obtain ⟨c, scope, mem, eight, _, little, first, second⟩ :=
      Stlur.releaseHalvesArgs hB hM hI q simd al
    obtain ⟨_, _, _, _, _, _, _, _, _, _, wr, _, atomic, rcw, _⟩ := q
    exact runOK2_mono_exc (fun _ => excTakenDone_of_readAbortDone)
      (memSetReleaseHalves_runOK2 hW ha64 hB hI scope rel wr ex atomic rcw mem eight simd little v first second)

end IsaWitness.Std.Cycle.Proof
