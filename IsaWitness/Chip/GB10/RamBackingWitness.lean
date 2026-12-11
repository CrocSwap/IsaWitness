/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.TranslateScope
public import IsaWitness.Chip.ReleaseRamReadBacking
public import IsaWitness.Std.Model.Closure.UserOnly.Primitives
public import IsaWitness.Std.Arch.Memory.Internal.StorePair
public import IsaWitness.Std.Arch.Translate.Proof.RamRead
public import IsaWitness.Std.Arch.Translate.Internal.L2.TopAddr

import all IsaWitness.Chip.GB10.TranslateScope
import all IsaWitness.Std.Model.Closure.UserOnly.Primitives

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure.UserOnly
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Chip
set_option autoImplicit false

namespace GB10
open TranslateScope

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private def fixtureWord : BitVec 64 := 0x8877665544332211#64

private noncomputable def mappedWith (cells : List (Nat × BitVec 8)) : State :=
  { mappedState with mem := cells.foldl ins2 mappedState.mem }

private theorem mappedWith_get (cells : List (Nat × BitVec 8)) (address : Nat) :
    (mappedWith cells).mem[address]? = match cells.reverse.find? (fun p => p.1 == address) with
    | some entry => some entry.2
    | none => mappedState.mem[address]? :=
  fold2_get cells mappedState.mem address

/-- Repair the original synthetic mapping with the four concrete loaded bytes. -/
theorem originalMapped_backed :
    ∃ s : State, s.regs = mappedState.regs ∧ ReadBacked 4 0x40000000 s := by
  refine ⟨mappedWith (wordBytes 0x40000000 fixtureWord), rfl, ?_⟩
  intro i bound
  change ∃ value, (mappedWith (wordBytes 0x40000000 fixtureWord)).mem[0x40000000 + i]? = some value
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rw [mappedWith_get]
  rcases indices with rfl | rfl | rfl | rfl
  · exact ⟨0x11#8, rfl⟩
  · exact ⟨0x22#8, rfl⟩
  · exact ⟨0x33#8, rfl⟩
  · exact ⟨0x44#8, rfl⟩

private def ramStart : Nat :=
  match gb10.memoryMap.head? with | some (.ram span) => span.start | _ => 0

private def ramWrites : List (Nat × BitVec 8) :=
  wordBytes 0x1000 (BitVec.ofNat 64 (ramStart + 0x741)) ++ wordBytes ramStart fixtureWord

private noncomputable def ramMapped : State := mappedWith ramWrites

private def ramMemory (address : Nat) : BitVec 8 :=
  match ramWrites.reverse.find? (fun p => p.1 == address) with
  | some entry => entry.2
  | none => mappedMem address

private theorem ramMemOf : memOf ramMapped = ramMemory := by
  funext a
  change ramMapped.mem.getD a 0#8 = ramMemory a
  rw [Std.ExtHashMap.getD_eq_getD_getElem?]
  change (mappedWith ramWrites).mem[a]?.getD 0#8 = ramMemory a
  rw [mappedWith_get]
  unfold ramMemory
  cases ramWrites.reverse.find? (fun p => p.1 == a) with
  | some p => rfl
  | none =>
    have known := congrFun memOf_mapped a
    change mappedState.mem.getD a 0#8 = mappedMem a at known
    rw [Std.ExtHashMap.getD_eq_getD_getElem?] at known
    exact known

private theorem ramReads :
    (translate mappedCfg (memOf ramMapped) (accessOf scopeAcc true) 0#64).reads =
      (translate mappedCfg (memOf mappedState) (accessOf scopeAcc true) 0#64).reads := by
  rw [ramMemOf, mapped_reads]
  decide +kernel

private theorem ramScope : InScope ramMapped 0#64 scopeAcc mappedCfg :=
  IsaWitness.Std.Mem.Store.inScope_transport gb10_inScope_mapped rfl ramReads
    (fun address present => IsaWitness.Std.Mem.Store.foldl_insert_isSome ramWrites Prod.fst Prod.snd
      mappedState.mem address present)

private def releaseRAM (alt : Alt) : Bool :=
  match alt.outcome with
  | .ok pa attrs _ _ => pa == ramStart && attrs.mairByte == 0xff#8 && !attrs.forceNC && alt.update.isNone
  | .fault .. => false

private theorem ramTranslated :
    ((translate mappedCfg (memOf ramMapped) (accessOf scopeAcc true) 0#64).alts.all releaseRAM) = true := by
  rw [ramMemOf]
  decide +kernel

private theorem byteInRam (i : Nat) (bound : i < 4) : InRam gb10 (ramStart + i) := by
  refine ⟨⟨ramStart, 524288⟩, ?_, ?_⟩
  · exact List.Mem.head _
  · show ramStart ≤ ramStart + i ∧ ramStart + i < ramStart + 524288
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _⟩

private theorem backingAtStart : ReadBacked 4 ramStart ramMapped := by
  intro i bound
  change ∃ value, (mappedWith ramWrites).mem[ramStart + i]? = some value
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rw [mappedWith_get]
  rcases indices with rfl | rfl | rfl | rfl
  · exact ⟨0x11#8, rfl⟩
  · exact ⟨0x22#8, rfl⟩
  · exact ⟨0x33#8, rfl⟩
  · exact ⟨0x44#8, rfl⟩

/-- The same two-table fixture with a populated data word now reaches profile
RAM and meets the backing premise at the actual physical read boundary. -/
theorem gb10_releaseRamReadBacking_witness :
    ∃ s desc after, AArch64_TranslateAddress 0#64 scopeAcc true 4 s = .ok desc after ∧
      desc.fault.statuscode = .Fault_None ∧ desc.paddress.address.toNat = 0x80000000 ∧
      ReleaseRamReadBacking gb10 after 4 desc.paddress.address.toNat ∧
      ∃ value finish, PhysMemRead desc 4 scopeAcc none after =
        .ok (CreatePhysMemRetStatus Fault.Fault_None, value) finish := by
  obtain ⟨desc, after, walk, alt, member, _, agrees, frame, _⟩ :=
    translateAddress ramScope ramScope.kind true 4
  have checked := List.all_eq_true.mp ramTranslated alt member
  cases actual : alt.outcome with
  | fault kind level =>
    simp only [releaseRAM, actual, Bool.false_eq_true] at checked
  | ok pa attrs dirty tag =>
    simp only [releaseRAM, actual, Bool.and_eq_true, beq_iff_eq] at checked
    have noUpdate : alt.update = none := Option.isNone_iff_eq_none.mp checked.2
    have afterMem : after.mem = ramMapped.mem := by
      rw [frame.2.1, noUpdate, applyUpdate, leafBase_mem]
    have correct : Agrees ramMapped 0#64 scopeAcc mappedCfg (.ok pa attrs dirty tag) desc :=
      actual ▸ agrees
    have address := correct.2.2.1.trans checked.1.1.1
    have backed : ReadBacked 4 desc.paddress.address.toNat after := by
      rw [address]
      intro i bound
      obtain ⟨v, atStart⟩ := backingAtStart i bound
      exact ⟨v, by rw [afterMem]; exact atStart⟩
    have base : ramStart = 0x80000000 := rfl
    have location : desc.paddress.address.toNat = 0x80000000 := address.trans base
    have inProfile : ∀ i, i < 4 → InRam gb10 (desc.paddress.address.toNat + i) := by
      rw [address]
      exact byteInRam
    obtain ⟨value, normal⟩ := physMemReadBacked 4 desc scopeAcc none after
      (by rw [location]; decide +kernel) (by rw [location]; decide +kernel) backed
    exact ⟨ramMapped, desc, after, walk, correct.2.1, location, (releaseRamReadBacking_iff _ _ _ _).2 ⟨inProfile, backed⟩, value, _, normal⟩

end GB10
end IsaWitness.Chip
end
