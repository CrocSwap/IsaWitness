/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.S3AtomicCallSat
public import IsaWitness.Std.Cycle.Proof.S3GapAtomicArgs
import all IsaWitness.Chip.GB10.S3AtomicCallSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.CycleL2Cfg
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

/-!
# Satisfiability of `memAtomicPremise_of_execInvW` (Gap 6) on GB10's mapped witness

Every hypothesis of `memAtomicPremise_of_execInvW`, including `DataMemoryBacked sX`, `MemPremises sX`, `ExecInvW` and
`PartTakenQ`'s atomic clause, holds at `Mapped.st false` with an 8-byte GPR atomic at VA 0, and the conclusion
`MemAtomicPremise` follows there.
-/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Chip.GB10.S3AtomicCallSat IsaWitness.Chip.GB10.CycleL2Sat

namespace IsaWitness.Chip.GB10.S3GapAtomicArgsSat
set_option autoImplicit false

public section

set_option maxRecDepth 100000 in
/-- **Non-vacuous satisfiability of Gap 6's discharge** (`memAtomicPremise_of_execInvW`). -/
theorem gb10_memAtomicArgs_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (k : Nat) (cmp op : BitVec k),
      DataMemoryBacked sX ∧ MemPremises sX ∧ ExecInvW W sX u ∧
      PartTakenQ u (.mem (.atomic va cmp op acc)) ∧
      (∃ n, k = 8 * n ∧ (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)) ∧
      (acc.read = true ∧ acc.write = true ∧ acc.exclusive = false) ∧
      featureAt sX.regs .FEAT_MTE_STORE_ONLY = false ∧
      MemAtomicPremise u va cmp op acc := by
  have hS := witAcc_inScope
  have hI := witSt_execInvW
  have hSec : Mem.security0 witSt.regs = SecurityState.SS_NonSecure := by
    have hNonSec := hI.1.1.1.2
    unfold Mem.security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  have hTme : Mem.tmeFlag witSt.regs = false := by
    have hNoTme : featureAt witSt.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
    unfold Mem.tmeFlag
    rw [hNoTme]; rfl
  have hQ : PartTakenQ witSt (.mem (.atomic 0#64 (0#64 : BitVec 64) (0#64 : BitVec 64) witAcc)) := by
    refine ⟨hS.el0.trans hI.1.1.1.1.user.el0.symm, hS.nonsecure.trans hSec.symm, rfl,
      hS.plain.1.trans hTme.symm, hS.plain.2.1, hS.plain.2.2.1, hS.plain.2.2.2.1,
      hS.plain.2.2.2.2.1, hS.plain.2.2.2.2.2, rfl, rfl, ⟨8, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩,
      rfl, rfl, rfl⟩
  have hSize : ∃ n, 64 = 8 * n ∧ (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :=
    ⟨8, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  have hRW : witAcc.read = true ∧ witAcc.write = true ∧ witAcc.exclusive = false := ⟨rfl, rfl, rfl⟩
  have hSO : featureAt witSt.regs .FEAT_MTE_STORE_ONLY = false := by decide +kernel
  exact ⟨[], witSt, witSt, 0#64, witAcc, 64, 0#64, 0#64, Mapped.dataBacked, Mapped.memPremises, hI, hQ,
    hSize, hRW, hSO,
    memAtomicPremise_of_execInvW _ _ _ _ Mapped.dataBacked Mapped.memPremises hI hQ hSize hRW hSO⟩


end

end IsaWitness.Chip.GB10.S3GapAtomicArgsSat
