/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreOrdered
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferTerminal
import all IsaWitness.Std.Cycle.Proof.S3StoreOrdered
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicMemoryNoME

/-!
# S3 Exclusive Store Call Obligation (`STXR` / `STLXR` / `STXP` / `STLXP`)

Proves `exclusiveMemStore_runOK2`: `RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX)` for
`Mem_set va n acc value u` when `acc.exclusive = true`, `acc.rcw = false`, `acc.write = true`.
Reuses `atomicStore_quantity_mem` and `memSet2_alignmentFault_mem` from `S3StoreOrdered`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **Exclusive store (`STXR` / `STLXR` / `STXP` / `STLXP`)**: `RunOK2` call obligation for
`Mem_set va n acc value u` with `acc.exclusive = true`, `acc.rcw = false`, `acc.write = true`. -/
theorem exclusiveMemStore_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (h : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : Translate.InScope u va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (exclusive : acc.exclusive = true) (noRcw : acc.rcw = false) (isWrite : acc.write = true)
    (memory : MemPremises u) (value : BitVec (n * 8))
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (backed : inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set va n acc value u) := by
  have data : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have guard : ∀ t, Frame u t →
      Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
        t (fun b u' => b = (!IsAligned__1 va n && !inQuantity16Flag va n) ∧ Frame t u') :=
    fun t frame => exclusiveAtomicAlignment_run (va := va) (n := n)
      scope.execEL0 scope.noA32 scope.aa64el0 memory gpr noRcw scope.plain.2.2.2.1
      (by rw [exclusive]; rfl) (by omega) frame
  unfold Mem_set
  simp only [Sail.BitVec.castWidth_eq]
  by_cases quantity : inQuantity16 va n
  · have good : ∀ t, Frame u t →
        Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
          t (fun b u' => b = false ∧ Frame t u') := fun t frame => by
      simpa only [exclusiveAlignmentDecision width, (inQuantity16Flag_iff va n).2 quantity,
        Bool.not_true, Bool.and_false] using guard t frame
    rcases atomicStore_quantity_mem hW ha64 hB scope gpr memory value width quantity
        (by rw [exclusive]; rfl) little good (backed quantity) isWrite h with
      ⟨⟨⟩, t, hok, hI'⟩ | ⟨final, herr, hDone⟩
    · rw [hok]
      exact (runOK2_ok () t).2 hI'
    · rw [herr]
      exact (runOK2_user (.Error_ExceptionTaken ()) final).2
        ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using hDone⟩
  · have flag : inQuantity16Flag va n = false := Bool.eq_false_iff.mpr fun yes =>
      quantity ((inQuantity16Flag_iff va n).1 yes)
    obtain ⟨final, herr, hDone⟩ := memSet2_alignmentFault_mem (va := va) hW ha64 false false value
      (fun t frame => (guard t frame).mono fun b u' ⟨hb, hf⟩ =>
        ⟨by simpa only [flag, (orderedCross_width width quantity).2, Bool.not_false, Bool.true_and] using hb, hf⟩)
      scope.plain.2.2.2.1 data h
    rw [herr]
    exact (runOK2_user (.Error_ExceptionTaken ()) final).2
      ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using hDone⟩


end

end IsaWitness.Std.Cycle.Proof
