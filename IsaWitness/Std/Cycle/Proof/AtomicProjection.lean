/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicTransferTerminal
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicTransferTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicMemoryNoME
import all IsaWitness.Std.Arch.Memory.Internal.Atomic
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Translate.Internal.PropsAddr
import all IsaWitness.Std.Model.Regime

public import IsaWitness.Std.Cycle.Proof.QueryProjection
public import IsaWitness.Std.Cycle.Proof.ReadAlignProjection
import all IsaWitness.Std.Cycle.Proof.S3AtomicCall
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem atomic_projection {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (hI : ExecInvP W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg} {n : Nat}
    (compare operand : BitVec (8 * n))
    (I : Translate.InScope u va acc c) (A : AtomicAcc acc)
    (memory : MemPremises u) (noStoreOnly : featureAt u.regs .FEAT_MTE_STORE_ONLY = false)
    (littleEndian : LdstKit.bigEnd u.regs = false)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (chunks : inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → DataChunk (Translate.applyUpdate c.ee u.mem alt.update) pa n)
    (htags : ∀ old final, MemAtomic va compare operand acc u = .ok old final → final.tags = u.tags) :
    RunOK2 (ExecInvP W sX) (fun v => projRegs v = projRegs sX)
      (fun v => v.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady v ∧ projRegs v = projRegs sX)
      (MemAtomic va compare operand acc u) := by
  have gpr := A.gpr
  have atomic := A.atomic
  have noMte := memory.noMTE2
  have noLs64 := I.plain.2.2.2.1
  have notFetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have hw := (execInv_iff.1 (execInvW_iff.1 hI.1).1).1
  have entry := abort_projection_terminal hw notFetch u rfl
  have step : NormalOrTakenWith (fun t => CycleEpilogueReady t ∧ projRegs t = projRegs u)
      (MemAtomic va compare operand acc) u (fun _ t => t.regs = u.regs) := by
    by_cases fits : inQuantity16 va n
    · exact memAtomic_normal_or_fault_with_terminal compare operand I A memory noStoreOnly littleEndian
        size (chunks fits) entry
    unfold MemAtomic
    simp only [narrowWord]
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert atomic (P := fun _ t => t = u) rfl)) ?_
    intro _ t eq; subst t
    have supported : (n == 1 || (n == 2 || (n == 4 || (n == 8 || n == 16)))) = true := by
      rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert supported (P := fun _ t => t = u) rfl)) ?_
    intro _ t eq; subst t
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk (deadWord 1654 (8 * n)) (fun _ _ f => f)))
      fun _ p f1 => ?_
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk (deadWord 1655 (8 * n)) (fun _ _ f => f)))
      fun _ q f2 => ?_
    have first := f1.trans f2
    have mq : featureAt q.regs .FEAT_MTE2 = false := first.1 ▸ noMte
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run
      (Runs.bind (Runs.ofOk (v := false) (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, mq])
        (Runs.pure (P := fun b t => b = false ∧ t = q) ⟨rfl, rfl⟩)))) fun _ t eq => ?_
    obtain ⟨rfl, rfl⟩ := eq
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    have guard := exclusiveAtomicAlignment_run (va := va) (n := n) I.execEL0 I.noA32 I.aa64el0 memory
      gpr A.plain.2 noLs64 (by rw [atomic]; simp) (by omega) first
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run guard) fun fault cut ⟨hFaultEq, nextFrame⟩ => ?_
    have f := first.trans nextFrame
    cases fault
    · simp only [Bool.false_eq_true, ite_false]
      have hQty : inQuantity16 va n := by
        cases hAl : IsAligned__1 va n
        · simp only [hAl, Bool.not_false, Bool.true_and] at hFaultEq
          have hFlag : inQuantity16Flag va n = true := by
            cases hf : inQuantity16Flag va n <;> simp [hf] at hFaultEq ⊢
          exact (inQuantity16Flag_iff va n).1 hFlag
        · exact inQuantity16_of_aligned1 size hAl
      exact (fits hQty).elim
    · simp only [ite_true]
      obtain ⟨t, bad, post⟩ := alignmentAbort_taken_with_terminal acc va noLs64
        (abort_projection_terminal hw notFetch cut f.1)
      refine .inr ⟨t, ?_, post⟩
      change EStateM.bind (AlignmentFault acc >>= AArch64_Abort va) _ cut = _
      rw [EStateM.bind, bad]
  rcases step with ⟨v, t, ok, hr⟩ | ⟨t, bad, ep, proj⟩
  · have strong := memAtomic_runOK2 hW ha64 hB hI.1 compare operand I A memory noStoreOnly
      littleEndian size chunks htags
    rw [ok] at strong ⊢
    exact (runOK2_ok v t).2 ⟨strong, by rw [hr]; exact hI.2⟩
  · rw [bad]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
      by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hI)⟩⟩

end
end IsaWitness.Std.Cycle.Proof
