/- SPDX-License-Identifier: Apache-2.0 -/
module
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
/-- A real STP-shaped call at the end of the writable page. The low eight bytes
reach PA 0x20ff8. The next page faults with no descriptor update. -/
public theorem split_store_sat (v : BitVec 128) :
    ∃ (s t z : State) (acc : AccessDescriptor) (lo : BitVec 64),
      (Mem.Call.writeP 0xff8#64 16 acc true v).run s = .error (.User (.Error_ExceptionTaken ())) z ∧
      (∀ j < 8, lo.extractLsb' (8*j) 8 = v.extractLsb' (8*j) 8) ∧
      t.mem = storeBytes (n := 8) s.mem 0x20ff8 lo ∧
      z.mem = t.mem ∧ EventsPrefix t z ∧ dataVATraceV2 (eventDelta t z) = [] := by
  have ram : ∀ alt ∈ (translate c1 (memOf s1) (accessOf dacc true) 0xff8#64).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2^56 := by
    intro a ha pa attrs ng gp ok
    obtain ⟨⟨_, _, _, eq⟩, _⟩ := lowAlt ha
    rw [eq] at ok
    cases ok
    exact ⟨by decide +kernel, by decide⟩
  have hi : BitVec.addInt 0xff8#64 (readHalf 16) = 0x1000#64 := by decide +kernel
  have r := split_store_abort (n := 16) witFp rfl MappedRW.dataBacked s1_inv host lowScope store rfl
    MappedRW.memPremises (.inr rfl) (by decide +kernel) (by unfold inQuantity16; decide +kernel)
    little v ram (by
      intro low t post
      rw [hi]
      obtain ⟨sc, bad⟩ := highAfter post
      refine ⟨sc, ?_⟩
      intro a ha pa atts ng gp ok
      obtain ⟨_, _, fault⟩ := (bad a ha).1
      rw [fault] at ok
      cases ok)
  rw [hi] at r
  rcases r with ⟨t, z, low, high, _, post, a, ha, _, _, _, _, ok, _⟩ | ⟨z, ab, first | second⟩
  · obtain ⟨_, _, fault⟩ := ((highAfter post).2 a ha).1
    rw [fault] at ok
    cases ok
  · obtain ⟨_, _, a, ha, _, _, _, fault⟩ := first
    obtain ⟨⟨_, _, _, ok⟩, _⟩ := lowAlt ha
    rw [ok] at fault
    cases fault
  · obtain ⟨t, ⟨x, lo, _, bytes, _, post⟩, pref, trace, a, ha, mem, _⟩ := second
    rw [((highAfter post).2 a ha).2] at mem
    refine ⟨s1, t, z, dacc, lo, ab, bytes, ?_, mem, pref, trace⟩
    obtain ⟨u, hu, _, _, _, _, ok, _, written, _⟩ := post
    obtain ⟨⟨_, _, _, eq⟩, none⟩ := lowAlt hu
    rw [eq] at ok
    cases ok
    rw [none] at written
    exact written
end IsaWitness.Chip.GB10.SplitStore
