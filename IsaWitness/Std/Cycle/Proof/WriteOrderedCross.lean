/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreOrderedCross
public import IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
import all IsaWitness.Std.Cycle.Proof.S3StoreOrdered
import all IsaWitness.Std.Cycle.Proof.S3StoreOrderedCross
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCross
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

public import IsaWitness.Std.Cycle.Proof.WriteOrderedChunk
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem orderedCrossWith {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (memory : MemPremises s)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (crosses : ¬ inQuantity16 va n)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u))
    (lanes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (ram : ∀ i < n, ∀ aligned t, t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      StoreWalked c acc va n s.mem t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
            ∀ k < 8, pa ≠ a + k)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    NormalOrTakenWith terminal (Mem_set__2 va n acc false false value) s (fun _ t => t.regs = s.regs) := by
  have aligned : isAligned va n = false := by
    cases check : isAligned va n
    · rfl
    · exact False.elim (crosses (inQuantity16_of_aligned (.inr width) check))
  have misaligned := isAligned1_false va n (.inr width) aligned
  have endian : BigEndian acc.acctype = BigEndian .AccessType_GPR := by
    rcases data with k | k <;> rw [k]
    rfl
  have raw := memSet2_byteCross_of_guard_with_terminal (terminal := terminal) scope endian memory
    guard noHalves value width false misaligned crosses little
    (fun m => CrossingReadMemory s c acc va n m ∧ StoreWalked c acc va n s.mem m)
    ⟨⟨fun _ _ => rfl, fun _ => id⟩, .refl⟩ ?_
  case refine_1 =>
    intro i inside flag byte t regs ⟨stable, walked⟩
    obtain ⟨here, prem⟩ := orderedRoomAtLane scope lanes memory stable regs inside
    have quantity : inQuantity16 (va + BitVec.ofNat 64 i) 1 :=
      inQuantity16_of_aligned (.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
    have outcome := orderedDataChunk here data prem flag byte quantity (.inl rfl) ordered
      (by intro alt member pa a g p result
          obtain ⟨ordinary, bound, _⟩ := ram i inside flag t regs stable walked alt member pa a g p result
          refine ⟨fun j hj => ?_, bound⟩
          simpa only [show j = 0 by omega, Nat.add_zero] using ordinary) (fun z eq => entry z (eq.trans regs))
    unfold AArch64_MemSingle_set
    rcases outcome with ⟨⟨⟩, u, completed, post⟩ | ⟨u, fault, ended⟩
    · have future j (hj : j < n) := storeDataPost_scopeFrame data flag
        (Sail.BitVec.castWidth byte) post (va + BitVec.ofNat 64 j) (accessOf acc true) (by
          intro alt member pa a g p result desc found k within b offset
          simpa only [show k = 0 by omega, Nat.add_zero] using
            (ram i inside flag t regs stable walked alt member pa a g p result).2.2 j hj desc
              (by rw [← stable.1 j hj]; exact found) b offset)
      have effect := future i inside
      refine .inl ⟨(), u, completed, effect.1.trans regs, ⟨
        ⟨fun j hj => (future j hj).2.1.trans (stable.1 j hj),
          fun address present => effect.2.2 address (stable.2 address present)⟩, ?_⟩⟩
      obtain ⟨alt, member, pa, a, g, p, result, -, memEq, -⟩ := post
      rw [memEq]
      exact .step flag i inside member result _ walked
    · exact .inr ⟨u, fault, ended⟩
  rcases raw with ⟨v, t, ok, hr, _⟩ | bad
  · exact .inl ⟨v, t, ok, hr⟩
  · exact .inr bad

public theorem orderedWriteWith {terminal : State → Prop} {u : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (exclusive : acc.exclusive = false) (atomic : acc.atomicop = false) (noRcw : acc.rcw = false)
    (memory : Mem.Store.MemPremises u) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (lanes : ¬ Mem.Store.inQuantity16 va n → ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c)
    (whole : Mem.Store.inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (bytes : ¬ Mem.Store.inQuantity16 va n → ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.StoreWalked c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → Translate.isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
            (va + BitVec.ofNat 64 j)).reads, ∀ k < 8, pa ≠ a + k)
    (entry : ∀ t, t.regs = u.regs → DataAbortEntryWith terminal t acc) :
    (∃ t, Mem_set va n acc value u = .ok () t ∧ t.regs = u.regs) ∨
      ∃ t, Mem_set va n acc value u = .error (.User (.Error_ExceptionTaken ())) t ∧ terminal t := by
  have notGcs : (acc.acctype == .AccessType_GCS) = false := by
    rcases data with k | k <;> rw [k] <;> rfl
  have gate t (frame : Translate.Proof.Frame u t) := Translate.Proof.ordAlignmentD_run (n := n) c scope frame memory
    notGcs exclusive atomic noRcw ordered (by rcases width with rfl | rfl | rfl | rfl | rfl <;> decide)
  have allOrdered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true := by
    simp only [exclusive, atomic, Bool.false_or]
    simpa only [Bool.or_assoc] using ordered
  have raw : NormalOrTakenWith terminal (Mem_set__2 va n acc false false value) u
      (fun _ t => t.regs = u.regs) := by
    cases fault : Translate.Proof.orderedAlignmentFault u va n
    · have good t (frame : Translate.Proof.Frame u t) := by simpa only [fault] using gate t frame
      by_cases qty : Mem.Store.inQuantity16 va n
      · exact orderedDataQuantity scope data memory noHalves value width qty allOrdered little good (whole qty) entry
      · obtain ⟨nonByte, misaligned⟩ := orderedCross_width width qty
        exact orderedCrossWith scope data noHalves memory value nonByte qty allOrdered little
          (fun t frame => by simpa only [misaligned, Bool.not_false, ite_true] using good t frame)
          (lanes qty) (bytes qty) entry
    · exact .inr (memSet2_alignmentFault_taken_with_terminal false false value
        (fun t frame => by simpa only [Bool.false_eq_true, ite_false, fault] using gate t frame)
        scope.plain.2.2.2.1 entry)
  unfold Mem_set
  simp only [Sail.BitVec.castWidth_eq]
  rcases raw with ⟨⟨⟩, t, ok, hr⟩ | bad
  · exact .inl ⟨t, ok, hr⟩
  · exact .inr bad

end IsaWitness.Std.Translate.Proof
