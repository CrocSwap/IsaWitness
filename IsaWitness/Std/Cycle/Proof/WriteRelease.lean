/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
public import IsaWitness.Std.Cycle.Proof.S3StoreReleaseHalf
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
import all IsaWitness.Std.Cycle.Proof.S3StoreReleasePhase
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
import all IsaWitness.Std.Cycle.Proof.S3StoreOrdered
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
public import IsaWitness.Std.Cycle.Proof.WriteOrderedChunk
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem releaseRegs {terminal : State → Prop} {s : State}
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (rel : acc.relsc = true) (memory : MemPremises s)
    (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : runVal (BigEndian acc.acctype) s = some false) (value : BitVec 128)
    (guard : ∀ u, Frame s u →
      Runs (if !IsAligned__1 va 16 then AArch64_UnalignedAccessFaults acc va 16 else pure false)
        u (fun flag next => flag = false ∧ Frame u next))
    (firstRam : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va 16)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      PairPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va 16)) va) c.ee 8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va 16))
          (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    NormalOrTakenWith terminal (Mem_set__2 va 16 acc false false value) s (fun _ t => t.regs = s.regs) := by
  let aligned := IsAligned__1 va 16
  obtain ⟨firstQuantity, secondQuantity⟩ := simdHalf_quantities eightAligned
  have ord : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true := by
    rw [rel]; exact Bool.or_true _
  have width8 : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide
  exact simdHalves_after_alignment scope eightAligned simd little guard value
    (fun t => ∃ low, PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 low t)
    (fun t => t.regs = s.regs)
    (by
      intro low t frame
      have here := inScope_same_regs_mem scope frame.1 frame.2.1
      have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
      rcases orderedDataChunk here (.inr simd) (simdHalf_memPremises scope memory frame.1)
        aligned low firstQuantity width8 ord (by rw [sameMem]; exact firstRam)
        (fun z hz => entry z (hz.trans frame.1)) with ⟨⟨⟩, u, completed, post⟩ | fault
      · rw [sameMem] at post
        obtain ⟨alt, member, pa, attrs, ng, gp, ok, regs, mem, _, _, choice, cycle, output, ptags⟩ := post
        exact Or.inl ⟨(), u, completed, regs.trans frame.1, low, alt, member, pa, attrs, ng, gp,
          ok, regs.trans frame.1, mem.trans (by rw [frame.2.1]; congr 1), choice.trans frame.2.2.2.1,
          cycle.trans frame.2.2.2.2.1, output.trans frame.2.2.2.2.2.1,
          ptags.trans frame.2.2.2.2.2.2⟩
      · exact Or.inr fault)
    (by
      intro high t regs ⟨low, post⟩
      obtain ⟨here, ram⟩ := secondRam low t post
      rcases orderedDataChunk here (.inr simd) (simdHalf_memPremises scope memory regs)
        aligned high secondQuantity width8 ord ram (fun z hz => entry z (hz.trans regs)) with
        ⟨⟨⟩, u, completed, _, _, _, _, _, _, _, hr, _⟩ | fault
      · exact Or.inl ⟨(), u, completed, hr.trans regs⟩
      · exact Or.inr fault)

public theorem releaseHalvesWith {terminal : State → Prop} {u : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (rel : acc.relsc = true) (ex : acc.exclusive = false)
    (atomic : acc.atomicop = false) (rcw : acc.rcw = false) (memory : Mem.Store.MemPremises u)
    (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (value : BitVec 128)
    (firstRam : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va 16)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      Mem.Store.PairPost u (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va 16)) va) c.ee 8 low t →
      Translate.InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (Translate.translate c (Translate.memOf t)
          (Translate.accessOf acc (IsAligned__1 va 16)) (BitVec.addInt va 8)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = u.regs → DataAbortEntryWith terminal t acc) :
    (∃ t, Mem_set va 16 acc value u = .ok () t ∧ t.regs = u.regs) ∨
      ∃ t, Mem_set va 16 acc value u = .error (.User (.Error_ExceptionTaken ())) t ∧ terminal t := by
  have notGcs : (acc.acctype == .AccessType_GCS) = false := by rw [simd]; rfl
  have ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true := by rw [rel, Bool.or_true]
  have gate t (frame : Translate.Proof.Frame u t) := Translate.Proof.ordAlignmentD_run (n := 16) c scope frame
    memory notGcs ex atomic rcw ordered (by decide)
  have raw : Translate.Proof.NormalOrTakenWith terminal (Mem_set__2 va 16 acc false false value) u
      (fun _ t => t.regs = u.regs) := by
    cases fault : Translate.Proof.orderedAlignmentFault u va 16
    · exact releaseRegs scope rel memory eightAligned simd little value
        (fun t frame => by have g := gate t frame; rw [fault] at g; exact g) firstRam secondRam entry
    · exact .inr (Translate.Proof.memSet2_alignmentFault_taken_with_terminal (n := 16) (va := va) (acc := acc) false false value
        (fun t frame => by have g := gate t frame; rw [fault] at g; exact g)
        scope.plain.2.2.2.1 entry)
  rw [Mem_set.eq_def]
  dsimp only
  rw [Sail.BitVec.castWidth_eq]
  rcases raw with ⟨⟨⟩, t, ok, hr⟩ | bad
  · exact .inl ⟨t, ok, hr⟩
  · exact .inr bad

end IsaWitness.Std.Translate.Proof
