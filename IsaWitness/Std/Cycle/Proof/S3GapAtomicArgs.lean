/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
public import IsaWitness.Std.Cycle.Proof.S3GapAtomic
public import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv

/-! # Gap 6 (`memAtomicArgs`): `MemAtomicPremise` from the invariant

`memAtomicPremise_of_execInvW` assembles all nine conjuncts of `MemAtomicPremise u va cmp op acc` at a call state in
`ExecInvW W sX u` under `DataMemoryBacked sX` and `PartTakenQ`'s atomic clause:

* `InScope`: `inScope_of_execInvW` on `partTakenQ_atomic_fixed` (EL0, non-secure, GPR, plain).
* `MemPremises u`: `memPremises_of_execInvW` from `MemPremises sX`.
* `FEAT_MTE_STORE_ONLY`: transported from `sX` (features are invariant).
* little-endian: `DataMemoryBacked.littleEndian` through `bigEndian_false_of_execInvW` and `LdstKit.bigEndian_run`.
* data chunks: `atomicChunks_of_execInvW` (one 16-byte quantity stays in its page).
* tags: the model's tag state is `Unit`.

The size (`k = 8 * n`, `n ∈ {1, 2, 4, 8, 16}`), the read/write/non-exclusive access fields, `FEAT_MTE_STORE_ONLY = false`
at `sX` and `MemPremises sX` are hypotheses: `PartTakenQ`'s atomic clause does not carry them. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- `LdstKit.bigEnd` is false at a call state in the invariant (`DataMemoryBacked.littleEndian`). -/
theorem bigEnd_false_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) : LdstKit.bigEnd u.regs = false := by
  have hu := hI.1.1.1.1.user
  have h := bigEndian_false_of_execInvW hB hI .AccessType_GPR rfl
  have hr := LdstKit.bigEndian_run u hu.el0 hu.aarch64 hu.noAArch32Above hu.aa64el0
  unfold Translate.runVal at h
  rw [hr] at h
  simpa using h

/-- **Gap 6 discharge**: every conjunct of `MemAtomicPremise` at a call state in the invariant. -/
theorem memAtomicPremise_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State} {k : Nat}
    (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    (hQ : PartTakenQ u (.mem (.atomic va cmp op acc)))
    (hSize : ∃ n, k = 8 * n ∧ (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16))
    (hRW : acc.read = true ∧ acc.write = true ∧ acc.exclusive = false)
    (hSO : featureAt sX.regs .FEAT_MTE_STORE_ONLY = false) :
    MemAtomicPremise u va cmp op acc := by
  obtain ⟨n, rfl, hn⟩ := hSize
  obtain ⟨hEl0, hNs, hTy, hTx, hNf, hFf, hLs, hTa, hA32, hAt, hRcw⟩ := partTakenQ_atomic_fixed hI hQ
  obtain ⟨c, hSc⟩ := inScope_of_execInvW hB hI va acc hEl0 hNs (Or.inl hTy) ⟨hTx, hNf, hFf, hLs, hTa, hA32⟩
  have hf : (Translate.accessOf acc (IsAligned__1 va n)).fetch = false := by
    simp only [Translate.accessOf, hTy]; decide
  exact ⟨n, rfl, c, hSc, ⟨hTy, hRW.1, hRW.2.1, hAt, hRW.2.2, hRcw⟩, memPremises_of_execInvW hB hI hM,
    (execInvW_featureAt_eq hI _).trans hSO, bigEnd_false_of_execInvW hB hI, hn,
    atomicChunks_of_execInvW hB hI hSc.cfg hf hn, fun _ _ _ => rfl⟩


/-- `memAtomicArgs` at its `S3GapTypes` shape with `GapCtx sX` unfolded (`S3Hyp` + `ReachExec` to `sX`): `MemPremises sX`
comes from `S3HypBase.memCfg` along the prefix, and `FEAT_MTE_STORE_ONLY = false` from the cycle start (features
are fixed along the prefix). The size and read/write/non-exclusive fields are the proposed `PartTakenQ` atomic
conjuncts (`hSize`, `hRW`); `hSO0` is batch 2's `S3HypBase.noMteStoreOnly`. Satisfiability: the unwrapped core's `gb10_memAtomicArgs_sat` (boss
2026-12-11) until l6-2's shared `gapCtx_sat` lands. -/
theorem memAtomicPremise_of_gapCtx {W : Footprint} {sX u : IsaWitness.Std.State} {k : Nat}
    (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor)
    {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg} {acc0 : AccessDescriptor}
    {sF : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3Hyp inv s c acc0) (hReach : ReachExec s sF sX drawn w)
    (hSO0 : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) (hQ : PartTakenQ u (.mem (.atomic va cmp op acc)))
    (hSize : ∃ n, k = 8 * n ∧ (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16))
    (hRW : acc.read = true ∧ acc.write = true ∧ acc.exclusive = false) :
    MemAtomicPremise u va cmp op acc := by
  have hM := memPremises_reachExec H hReach H.memCfg
  have hFI := (reachExec_execInv_base H.toS3HypBase hReach).2.2
  have hSO : featureAt sX.regs .FEAT_MTE_STORE_ONLY = false := by
    rw [← hSO0]; simp [featureAt, hFI]
  exact memAtomicPremise_of_execInvW va cmp op acc hB hM hI hQ hSize hRW hSO



/-- **Gap 6 closer**: the atomic call-site premise from the gap context alone. `hSize` and `hRW` come from
`PartTakenQ`'s `.atomic` clause (S3TakenQ, port db975ea). -/
theorem memAtomicArgs_of_gapCtx {W : Footprint} {sX u : IsaWitness.Std.State} {k : Nat}
    (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor)
    {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg} {acc0 : AccessDescriptor}
    {sF : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3Hyp inv s c acc0) (hReach : ReachExec s sF sX drawn w)
    (hSO0 : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) (hQ : PartTakenQ u (.mem (.atomic va cmp op acc))) :
    MemAtomicPremise u va cmp op acc := by
  have hQ' := hQ
  unfold PartTakenQ at hQ'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hSize, hR, hW, hE⟩ := hQ'
  exact memAtomicPremise_of_gapCtx va cmp op acc H hReach hSO0 hB hI hQ hSize ⟨hR, hW, hE⟩

end

end IsaWitness.Std.Cycle.Proof
