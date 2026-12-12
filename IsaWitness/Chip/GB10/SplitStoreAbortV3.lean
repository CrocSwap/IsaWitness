/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SplitAbortV3
public import IsaWitness.Std.Cycle.Proof.TypedSingleNoSve
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutPair
public import IsaWitness.Chip.GB10.SplitStoreInjective
import all IsaWitness.Chip.GB10.SplitStoreDisjoint
import all IsaWitness.Chip.GB10.SplitStoreInjective
import all IsaWitness.Chip.GB10.SplitStoreTrace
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
private theorem lowTraceBoth (x t : State) (lo : BitVec (8 * 8)) (fr : Frame s1 x)
    (ok : AArch64_MemSingle_set__1 0xff8#64 8 dacc true false lo x = .ok () t) :
    EventsPrefix x t ∧ NoSveData x t ∧ dataVATraceV2 (eventDelta x t) = [(some 0xff8,8,true)] := by
  have a : TypedMem.Access 0xff8#64 8 dacc true :=
    .of_quantity d_el0 ⟨.inl rfl, scope.nonsecure, d_plain⟩ rfl (.inr (.inr (.inr (.inl rfl))))
      (by unfold inQuantity16; decide +kernel)
  obtain ⟨p, tr⟩ := lowTrace x t lo fr ok
  have inv := execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 s1_inv
  exact ⟨p, (a.write_noSve MappedRW.dataBacked MappedRW.memPremises wbHost mappedWB inv ok).2.1, tr⟩

/-- The mapped low half commits. The high half faults at the next page. -/
public theorem split_cut_satV3 (v : BitVec 128) :
    ∃ (s z : State) (acc : AccessDescriptor),
      (Mem.Call.writeP 0xff8#64 16 acc true v).run s = .error (.User (.Error_ExceptionTaken ())) z ∧
      NoSveData s z ∧ MemFaultCutV3 s z [(true, 0xff8#64, 16)] 8 (byteWrites 0xff8#64 v 8) := by
  have ram : ∀ alt ∈ (translate c1 (memOf s1) (accessOf dacc true) 0xff8#64).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2^56 := by
    intro a ha pa attrs ng gp ok
    obtain ⟨⟨_, _, _, eq⟩, _⟩ := lowAlt ha
    rw [eq] at ok
    cases ok
    exact ⟨by decide +kernel, by decide⟩
  have hi : BitVec.addInt 0xff8#64 (readHalf 16) = 0x1000#64 := by decide +kernel
  have secondRam : ∀ low t, StorePost s1 (translate c1 (memOf s1) (accessOf dacc true) 0xff8#64)
      c1.ee (readHalf 16) low t →
      InScope t (BitVec.addInt 0xff8#64 (readHalf 16)) dacc c1 ∧
        ∀ alt ∈ (translate c1 (memOf t) (accessOf dacc true) (BitVec.addInt 0xff8#64 (readHalf 16))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf 16, isMMIO (pa + i) = false) ∧ pa + readHalf 16 ≤ 2^56 := by
      intro low t post
      rw [hi]
      obtain ⟨sc, bad⟩ := highAfter post
      refine ⟨sc, ?_⟩
      intro a ha pa atts ng gp ok
      obtain ⟨_, _, fault⟩ := (bad a ha).1
      rw [fault] at ok
      cases ok
  have aligned : isAligned 0xff8#64 (16/2) = true := by decide +kernel
  have crosses : ¬ inQuantity16 0xff8#64 16 := by unfold inQuantity16; decide +kernel
  have r := split_store_abort (n := 16) witFp rfl MappedRW.dataBacked s1_inv host lowScope store rfl
    MappedRW.memPremises (.inr rfl) aligned crosses little v ram secondRam
  rw [hi] at r
  rcases r with ⟨t, z, low, high, _, post, a, ha, _, _, _, _, ok, _⟩ | ⟨z, ab, _⟩
  · obtain ⟨_, _, fault⟩ := ((highAfter post).2 a ha).1
    rw [fault] at ok
    cases ok
  refine ⟨s1, z, dacc, ab, ?_⟩
  obtain ⟨-, k, -, -, bytes, stop⟩ := split_store_bytes (n := 16) witFp rfl MappedRW.dataBacked s1_inv
    host lowScope store rfl MappedRW.memPremises (.inr rfl) aligned crosses little v ram secondRam lowTrace ab
  rcases stop with ⟨_, a, ha, _, _, _, fault⟩ | ⟨rfl, _⟩
  · obtain ⟨⟨_, _, _, ok⟩, _⟩ := lowAlt ha
    rw [ok] at fault
    cases fault
  obtain ⟨ns, j, -, hj, cut⟩ := memSplit_store_abortCutV3 (n := 16) witFp rfl MappedRW.dataBacked s1_inv
    host lowScope store rfl MappedRW.memPremises (.inr rfl) aligned crosses little v ram secondRam lowTraceBoth
    split_disjoint (by decide +kernel) (split_inj _) ab
  rcases hj with rfl | rfl
  · have hm := (bytes (true, some 0xff8)).mpr (by decide +kernel)
    have := (cut.1.bytes _).mp hm
    simp at this
  · exact ⟨ns, cut⟩

end IsaWitness.Chip.GB10.SplitStore
