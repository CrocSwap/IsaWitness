/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreOrdered
public import IsaWitness.Std.Cycle.Proof.S3StoreByteCross
import all IsaWitness.Std.Cycle.Proof.S3StoreOrdered
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-!
# S3 write side: ordered stores, all cases

An ordered plain store (`Mem_set`, acquire/release descriptor, GPR) at a call state `u` of the instruction
started at `sX` either completes keeping `ExecInvW W sX`, or takes a data abort into `ReadAbortDone W sX`:
the single-quantity case (`S3StoreOrdered`), the alignment fault, and the crossing case, which runs byte by byte.

**Memory-aware copy.** `orderedStore_cross_mem` is a copy of the private
`UserView.DecodeEL0.OrderedTerminal.orderedStore_cross_with_terminal` on the state-level byte-cross combinator
of `S3StoreByteCross` and the ordered chunk store of `S3StoreOrdered`, so that a lane's abort sees the lane's
`ExecInvW`. Kept local because changing `OrderedTerminal` in place rebuilds 114 modules (owner's decision).

Tags: each completed chunk keeps tags by its `StorePost` (S1 amendment, signed by Doug 2026-12-10: `StorePost` carries `s'.tags = s.tags`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem orderedStore_cross_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (crosses : ¬ inQuantity16 va n)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (isWrite : acc.write = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u))
    (lanes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (ram : ∀ i < n, ∀ aligned t, t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
            ∀ k < 8, pa ≠ a + k) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_set__2 va n acc false false value) s
      (fun _ t => t.regs = s.regs ∧ Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) := by
  have aligned : isAligned va n = false := by
    cases check : isAligned va n
    · rfl
    · exact False.elim (crosses (inQuantity16_of_aligned (.inr width) check))
  have misaligned := isAligned1_false va n (.inr width) aligned
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by rw [gpr]; rfl
  have endian : BigEndian acc.acctype = BigEndian .AccessType_GPR := by rw [gpr]
  have notFetch : ∀ al, (accessOf acc al).fetch = false := by intro al; unfold accessOf; rw [gpr]; rfl
  have raw := memSet2_byteCross_of_guard_state (terminal := Cycle.Proof.ReadAbortDone W sX) scope endian memory
    guard noHalves value width false misaligned crosses little
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) ⟨h, fun _ _ => rfl, fun _ => id⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, by rw [fr.2.1]; exact st.2⟩)
    (fun k a st => ⟨Cycle.Proof.execInvW_same (s := a) (t := bumpState k a) rfl rfl rfl st.1, st.2⟩) ?_
  case refine_1 =>
    intro i inside flag byte t regs ⟨hT, stable⟩
    obtain ⟨here, prem⟩ := orderedRoomAtLane scope lanes memory stable regs inside
    have quantity : inQuantity16 (va + BitVec.ofNat 64 i) 1 :=
      inQuantity16_of_aligned (.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
    have outcome := atomicStoreChunk_mem hW ha64 hT here gpr prem flag byte quantity (.inl rfl) ordered
      (by intro alt member pa a g p result
          obtain ⟨ordinary, bound, _⟩ := ram i inside flag t regs stable alt member pa a g p result
          refine ⟨fun j hj => ?_, bound⟩
          simpa only [show j = 0 by omega, Nat.add_zero] using ordinary)
    unfold AArch64_MemSingle_set
    rcases outcome with ⟨⟨⟩, u, completed, post⟩ | ⟨u, fault, ended⟩
    · have hU : Cycle.Proof.ExecInvW W sX u :=
        Cycle.Proof.execInvW_storePost hB hT here.cfg (notFetch flag) isWrite
          (by
            intro _ _ pa _ _ _ _ k hk
            obtain rfl : k = 0 := by omega
            rfl)
          post (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := post; exact ht)
      have future j (hj : j < n) := storeDataPost_scopeFrame (.inl gpr) flag
        (Sail.BitVec.castWidth byte) post (va + BitVec.ofNat 64 j) (accessOf acc true) (by
          intro alt member pa a g p result desc found k within b offset
          simpa only [show k = 0 by omega, Nat.add_zero] using
            (ram i inside flag t regs stable alt member pa a g p result).2.2 j hj desc
              (by rw [← stable.1 j hj]; exact found) b offset)
      have effect := future i inside
      exact .inl ⟨(), u, completed, effect.1.trans regs, hU,
        fun j hj => (future j hj).2.1.trans (stable.1 j hj),
        fun address present => effect.2.2 address (stable.2 address present)⟩
    · exact .inr ⟨u, fault, ended⟩
  exact raw

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **The ordered store call obligation.** At a call state `u` (`ExecInvW W sX u`), an ordered plain GPR store
(`Mem_set`, acquire/release descriptor) either completes keeping `ExecInvW W sX` or takes a data abort
(translation fault, alignment fault, misaligned-atomic choice, or a lane's fault when it crosses a 16-byte
quantity) into `ReadAbortDone W sX`. Premises follow `orderedMemStore_normal_or_fault_with_terminal`; the
completed chunks keep tags by their `StorePost`. -/
theorem memSetOrdered_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (exclusive : acc.exclusive = false) (atomic : acc.atomicop = false) (noRcw : acc.rcw = false)
    (isWrite : acc.write = true) (memory : Mem.Store.MemPremises u) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (lanes : ¬ Mem.Store.inQuantity16 va n → ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c)
    (whole : Mem.Store.inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (bytes : ¬ Mem.Store.inQuantity16 va n → ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → Translate.isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
            (va + BitVec.ofNat 64 j)).reads, ∀ k < 8, pa ≠ a + k) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set va n acc value u) := by
  have data : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have gate t (frame : Translate.Proof.Frame u t) := Translate.Proof.orderedAlignment_run (n := n) c scope frame memory gpr
    exclusive atomic noRcw ordered (by rcases width with rfl | rfl | rfl | rfl | rfl <;> decide)
  have allOrdered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true := by
    simp only [exclusive, atomic, Bool.false_or]
    simpa only [Bool.or_assoc] using ordered
  have raw : Translate.Proof.NormalOrTakenWith (ReadAbortDone W sX) (Mem_set__2 va n acc false false value) u
      (fun _ t => ExecInvW W sX t) := by
    cases fault : Translate.Proof.orderedAlignmentFault u va n
    · have good t (frame : Translate.Proof.Frame u t) := by simpa only [fault] using gate t frame
      by_cases qty : Mem.Store.inQuantity16 va n
      · exact Translate.Proof.atomicStore_quantity_mem hW ha64 hB scope gpr memory value width qty allOrdered
          little good (whole qty) isWrite h
      · obtain ⟨nonByte, misaligned⟩ := Translate.Proof.orderedCross_width width qty
        rcases Translate.Proof.orderedStore_cross_mem hW ha64 hB h scope gpr memory value nonByte qty allOrdered
          isWrite little (fun t frame => by simpa only [misaligned, Bool.not_false, ite_true] using good t frame)
          (lanes qty) (bytes qty) with ⟨out, t, written, _, hfin, _⟩ | failed
        · exact .inl ⟨out, t, written, hfin⟩
        · exact .inr failed
    · exact .inr (Translate.Proof.memSet2_alignmentFault_mem hW ha64 false false value
        (fun t frame => by simpa only [Bool.false_eq_true, ite_false, fault] using gate t frame)
        scope.plain.2.2.2.1 data h)
  have hrun : Mem_set va n acc value u = Mem_set__2 va n acc false false value u := by
    unfold Mem_set
    simp only [Sail.BitVec.castWidth_eq]
  rw [hrun]
  rcases raw with ⟨⟨⟩, t, written, hfin⟩ | ⟨tE, taken, hdone⟩
  · rw [written]
    exact (runOK2_ok _ _).2 hfin
  · rw [taken]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

end


end IsaWitness.Std.Cycle.Proof
