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
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem release_after_alignment {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (rel : acc.relsc = true) (wr : acc.write = true) (memory : MemPremises s)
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
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_set__2 va 16 acc false false value) s
      (fun _ t => Cycle.Proof.ExecInvW W sX t) := by
  let aligned := IsAligned__1 va 16
  obtain ⟨firstQuantity, secondQuantity⟩ := simdHalf_quantities eightAligned
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [simd]; rfl
  have isWrite : (accessOf acc aligned).write = true := wr
  have width8 : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide
  exact simdHalves_after_alignment scope eightAligned simd little guard value
    (fun t => Cycle.Proof.ExecInvW W sX t ∧
      ∃ low, PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 low t)
    (fun t => Cycle.Proof.ExecInvW W sX t)
    (by
      intro low t frame
      have here := inScope_same_regs_mem scope frame.1 frame.2.1
      have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
      have hT : Cycle.Proof.ExecInvW W sX t :=
        Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h
      rcases releaseHalf hW ha64 hT here rel (simdHalf_memPremises scope memory frame.1)
        simd aligned low firstQuantity (by rw [sameMem]; exact firstRam) with
        ⟨⟨⟩, u, completed, post⟩ | fault
      · have hU : Cycle.Proof.ExecInvW W sX u :=
          Cycle.Proof.execInvW_pairPost hB hT here.cfg noFetch isWrite
            (Cycle.Proof.storePage_of_quantity width8 firstQuantity) post
              (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := post; exact ht)
        rw [sameMem] at post
        obtain ⟨alt, member, pa, attrs, ng, gp, ok, regs, mem, choice, cycle, output, ptags⟩ := post
        exact Or.inl ⟨(), u, completed, regs.trans frame.1, hU, low, alt, member, pa, attrs, ng, gp,
          ok, regs.trans frame.1, mem.trans (by rw [frame.2.1]), choice.trans frame.2.2.2.1,
          cycle.trans frame.2.2.2.2.1, output.trans frame.2.2.2.2.2.1,
          ptags.trans frame.2.2.2.2.2.2⟩
      · exact Or.inr fault)
    (by
      intro high t regs ⟨hT, low, post⟩
      obtain ⟨here, ram⟩ := secondRam low t post
      rcases releaseHalf hW ha64 hT here rel (simdHalf_memPremises scope memory regs)
        simd aligned high secondQuantity ram with ⟨⟨⟩, u, completed, post2⟩ | fault
      · exact Or.inl ⟨(), u, completed,
          Cycle.Proof.execInvW_pairPost hB hT here.cfg noFetch isWrite
            (Cycle.Proof.storePage_of_quantity width8 secondQuantity) post2
              (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := post2; exact ht)⟩
      · exact Or.inr fault)

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false


set_option maxHeartbeats 800000 in
/-- Ordered SIMD release on an 8-byte boundary. The ordered alignment
decision includes SCTLR.nAA at offsets of 8 modulo 16. -/
public theorem memSetReleaseHalves_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (rel : acc.relsc = true) (wr : acc.write = true) (ex : acc.exclusive = false)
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
            (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set va 16 acc value u) := by
  have notGcs : (acc.acctype == .AccessType_GCS) = false := by rw [simd]; rfl
  have notFetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [simd]; rfl
  have ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true := by rw [rel, Bool.or_true]
  have gate t (frame : Translate.Proof.Frame u t) := Translate.Proof.ordAlignmentD_run (n := 16) c scope frame
    memory notGcs ex atomic rcw ordered (by decide)
  have raw : Translate.Proof.NormalOrTakenWith (ReadAbortDone W sX) (Mem_set__2 va 16 acc false false value) u
      (fun _ t => ExecInvW W sX t) := by
    cases fault : Translate.Proof.orderedAlignmentFault u va 16
    · exact Translate.Proof.release_after_alignment hW ha64 hB h scope rel wr memory eightAligned simd little value
        (fun t frame => by have g := gate t frame; rw [fault] at g; exact g) firstRam secondRam
    · exact .inr (Translate.Proof.memSet2_alignmentFault_mem (n := 16) (va := va) (acc := acc) hW ha64 false false value
        (fun t frame => by have g := gate t frame; rw [fault] at g; exact g)
        scope.plain.2.2.2.1 notFetch h)
  rw [Mem_set.eq_def]
  dsimp only
  rw [Sail.BitVec.castWidth_eq]
  rcases raw with ⟨⟨⟩, final, completed, hfin⟩ | ⟨tE, taken, hdone⟩
  · rw [completed]
    exact (runOK2_ok _ _).2 hfin
  · rw [taken]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

end IsaWitness.Std.Cycle.Proof
