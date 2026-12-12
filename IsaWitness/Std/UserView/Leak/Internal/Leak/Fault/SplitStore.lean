/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairQuantity
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairAlignedCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreData
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import IsaWitness.Std.Arch.Memory.Internal.MemSet2
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.AbortTerminal
import all IsaWitness.Std.Arch.Translate.Defs.Run
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.PairLow
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.StoreHalf
public import IsaWitness.Std.Arch.Memory.Defs.MemReadPair
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

set_option maxHeartbeats 2000000
/-- A split store completes both halves, faults immediately, or executes the low half with
the original low bytes and then faults before any data event of the high half. -/
public theorem split_store_abort {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (host : c.regime = .Regime_EL20) (scope : InScope u va acc c) (store : StoreAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (memory : MemPremises u) (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (firstRam : ∀ alt ∈ (translate c (memOf u) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56) :
    (∃ t z low high,
      (Mem.Call.writeP va n acc true v).run u = .ok () z ∧
      StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low t ∧
      StorePost t (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))) c.ee
        (readHalf n) high z) ∨
    ∃ z, (Mem.Call.writeP va n acc true v).run u = .error (.User (.Error_ExceptionTaken ())) z ∧
    ((EventsPrefix u z ∧ dataVATraceV2 (eventDelta u z) = [] ∧
      ∃ a ∈ (translate c (memOf u) (accessOf acc true) va).alts, z.mem = applyUpdate c.ee u.mem a.update ∧ ∃ k l, a.outcome = .fault k l) ∨
    ∃ t, (∃ (x : State) (low : BitVec (readHalf n * 8)), Frame u x ∧
        (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8) ∧
        AArch64_MemSingle_set__1 va (readHalf n) acc true false low x = .ok () t ∧
        StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) (Sail.BitVec.castWidth low) t) ∧
      EventsPrefix t z ∧ dataVATraceV2 (eventDelta t z) = [] ∧
      ∃ a ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
        z.mem = applyUpdate c.ee t.mem a.update ∧ ∃ k l, a.outcome = .fault k l) := by
  let stop := fun z : State =>
      (EventsPrefix u z ∧ dataVATraceV2 (eventDelta u z) = [] ∧
        ∃ a ∈ (translate c (memOf u) (accessOf acc true) va).alts, z.mem = applyUpdate c.ee u.mem a.update ∧ ∃ k l, a.outcome = .fault k l) ∨
      ∃ t, (∃ (x : State) (low : BitVec (readHalf n * 8)), Frame u x ∧
          (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8) ∧
          AArch64_MemSingle_set__1 va (readHalf n) acc true false low x = .ok () t ∧
          StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) (Sail.BitVec.castWidth low) t) ∧
        EventsPrefix t z ∧ dataVATraceV2 (eventDelta t z) = [] ∧
        ∃ a ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          z.mem = applyUpdate c.ee t.mem a.update ∧ ∃ k l, a.outcome = .fault k l
  have halfWidth : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n = 16 := by
    rw [readHalf_eq]; omega
  have halfAligned : isAligned va (readHalf n) = true := by rwa [readHalf_eq]
  have firstQuantity := inQuantity16_of_aligned halfWidth halfAligned
  have secondQuantity := readSecond_quantity (va := va) width aligned
  have premises {t : State} (regs : t.regs = u.regs) : MemPremises t :=
    ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
      (runVal_regs (alignmentEnforced_det u scope.execEL0) regs).trans memory.noAlignCheck⟩
  have notFetch : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  have isWrite : (accessOf acc true).write = true := store.write
  have runPair := pair_low_post (terminal := stop) scope store memory gpr v width aligned crosses little
    (fun t => Cycle.Proof.ExecInvW W sX t ∧
      ∃ (x : State) (low : BitVec (readHalf n * 8)), Frame u x ∧
        (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8) ∧
        AArch64_MemSingle_set__1 va (readHalf n) acc true false low x = .ok () t ∧
        StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) (Sail.BitVec.castWidth low) t)
    (by
      intro low t frame bytes
      have here := inScope_same_regs_mem scope frame.1 frame.2.1
      have sameMem : memOf t = memOf u := by unfold memOf; rw [frame.2.1]
      have hT : Cycle.Proof.ExecInvW W sX t :=
        Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h
      rcases half_fault hW ha64 hT here store gpr host low (premises frame.1) halfWidth firstQuantity
        (by rw [sameMem]; exact firstRam) with ⟨⟨⟩, after, completed, post⟩ | fault
      · have hAfter : Cycle.Proof.ExecInvW W sX after :=
          Cycle.Proof.execInvW_storePost hB hT here.cfg notFetch isWrite
            (Cycle.Proof.storePage_of_quantity halfWidth firstQuantity) post
            (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := post; exact ht)
        have same : after.regs = t.regs := by
          obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
          exact regs
        rw [sameMem] at post
        exact Or.inl ⟨(), after, completed, same.trans frame.1, hAfter, t, low, frame, bytes, completed, StorePost.before frame post⟩
      · obtain ⟨endSt, bad, pref, trace, alt, hm, mem, fails⟩ := fault
        refine Or.inr ⟨endSt, bad, Or.inl ⟨(EventsPrefix.of_eq frame.2.2.1).trans pref, ?_, alt, ?_, ?_, fails⟩⟩
        · unfold eventDelta at trace ⊢
          rwa [frame.2.2.1] at trace
        · rwa [sameMem] at hm
        · rwa [frame.2.1] at mem)
    (fun z => ∃ t low high,
      StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low t ∧
      StorePost t (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))) c.ee (readHalf n) high z)
    (by
      intro high t regs ⟨hT, x, low, fr, bytes, ok, post⟩
      obtain ⟨here, ram⟩ := secondRam _ t post
      rcases half_fault hW ha64 hT here store gpr host high (premises regs) halfWidth secondQuantity ram with
        ⟨⟨⟩, after, completed, post2⟩ | fault
      · exact Or.inl ⟨(), after, completed, t, _, _, post, post2⟩
      · obtain ⟨endSt, bad, pref, trace, a, ha, mem, fails⟩ := fault
        exact Or.inr ⟨endSt, bad, Or.inr ⟨t, ⟨x, low, fr, bytes, ok, post⟩, pref, trace, a, ha, mem, fails⟩⟩)
  have wrapper : (Mem.Call.writeP va n acc true v).run u = Mem_set__2 va n acc true false v u := by
    change Mem_set__1 va n acc true v u = _
    unfold Mem_set__1
    simp only [Sail.BitVec.castWidth_eq]
  rw [wrapper]
  rcases runPair with ⟨⟨⟩, z, ok, t, low, high, h1, h2⟩ | ⟨z, bad, done⟩
  · exact .inl ⟨t, z, low, high, ok, h1, h2⟩
  · exact .inr ⟨z, bad, done⟩
end IsaWitness.Std.Translate.Proof
