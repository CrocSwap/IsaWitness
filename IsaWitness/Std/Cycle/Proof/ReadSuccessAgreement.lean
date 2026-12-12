/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.QueryProjection
public import IsaWitness.Std.Cycle.Proof.ReadAlignProjection
public import IsaWitness.Std.Cycle.Proof.S3WriteStore
import all IsaWitness.Std.Cycle.Proof.S3AtomicCall
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Arch.Memory.Defs.StoreProof
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.Arch.Translate.Defs.Run
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem execInvP_readPost {W : Footprint} {sX s t : State} (h : ExecInvP W sX s)
    {va : BitVec 64} {c : Translate.Cfg} {a : Translate.Access} {n : Nat} {v : BitVec (n * 8)}
    (cfg : cfgAt s va = some c)
    (post : ReadPost s (translate c (memOf s) a va) c.ee n v t) : ExecInvP W sX t := by
  have copy := post
  obtain ⟨_, _, _, _, _, _, _, hr, _, _, _, _, _, tags⟩ := copy
  exact ⟨execInvW_readPost h.1 cfg post tags, by rw [hr]; exact h.2⟩

theorem execInvP_storePost {W : Footprint} {sX s t : State} (h : ExecInvP W sX s)
    {va : BitVec 64} {c : Translate.Cfg} {a : Translate.Access} {n : Nat} {v : BitVec (8 * n)}
    (back : DataMemoryBacked sX) (cfg : cfgAt s va = some c) (hf : a.fetch = false) (hw : a.write = true)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (q : inQuantity16 va n)
    (post : StorePost s (translate c (memOf s) a va) c.ee n v t) : ExecInvP W sX t := by
  have copy := post
  obtain ⟨_, _, _, _, _, _, _, hr, _, _, _, _, _, _, tags⟩ := copy
  exact ⟨execInvW_storePost back h.1 cfg hf hw
    (fun _ mem _ _ _ _ ok => page_of_quantity width q mem ok) post tags, by rw [hr]; exact h.2⟩

theorem readSingle_projection {W : Footprint} {sX s : State} (h : ExecInvP W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : InScope s va acc c) (aligned : Bool)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (memory : MemPremises s)
    (data : DataLoadAcc acc)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa { s with mem := applyUpdate c.ee s.mem alt.update }) :
    RunOK2 (ExecInvP W sX) (fun t => projRegs t = projRegs sX)
      (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      (AArch64_MemSingle_read va n acc aligned s) := by
  have hw := (execInv_iff.1 (execInvW_iff.1 h.1).1).1
  have nf : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with e | e <;> rw [e] <;> rfl
  rcases memSingleRead_dataChunk_normal_or_fault_with_terminal scope width data aligned quantity
      memory ordered backed (abort_projection_terminal hw nf s rfl) with
    ⟨v, t, ok, post⟩ | ⟨t, taken, ep, proj⟩
  · rw [ok]; exact (runOK2_ok _ _).2 (execInvP_readPost h scope.cfg post)
  · rw [taken]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
      by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP h)⟩⟩

theorem writeSingle_projection {W : Footprint} {sX s : State} (h : ExecInvP W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : InScope s va acc c) (aligned : Bool)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (memory : MemPremises s)
    (data : StoreAcc acc) (back : DataMemoryBacked sX) (v : BitVec (n * 8))
    (good : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    ∃ t, AArch64_MemSingle_set va n acc aligned v s = .ok () t ∧ ExecInvP W sX t := by
  obtain ⟨u, t, ok, post⟩ := storeSingle_run aligned (Sail.BitVec.castWidth v) scope data
    memory.lse2 memory.noMTE2 width quantity good
  have nf : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases data.gpr with e | e <;> rw [e] <;> rfl
  exact ⟨t, ok, execInvP_storePost h back scope.cfg nf data.write width quantity post⟩

end
end IsaWitness.Std.Cycle.Proof
