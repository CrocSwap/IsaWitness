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
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem half_fault {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX t : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX t) {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat} (scope : InScope t va acc c) (store : StoreAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (host : c.regime = .Regime_EL20) (value : BitVec (n * 8)) (memory : MemPremises t)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ram : ∀ alt ∈ (translate c (memOf t) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    NormalOrTakenWith (fun z => EventsPrefix t z ∧ dataVATraceV2 (eventDelta t z) = [] ∧
      ∃ a ∈ (translate c (memOf t) (accessOf acc true) va).alts, z.mem = applyUpdate c.ee t.mem a.update ∧ ∃ k l, a.outcome = .fault k l) (AArch64_MemSingle_set__1 va n acc true false value) t
      (fun _ t' => StorePost t (translate c (memOf t) (accessOf acc true) va) c.ee n
        (Sail.BitVec.castWidth value) t') := by
  have data : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf t) (accessOf acc true) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf t) (accessOf acc true) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected hmem
      rw [singleton, List.mem_singleton] at hmem
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    obtain ⟨v, t', actual, post⟩ := storeSingle_run true value scope store memory.lse2 memory.noMTE2
      width quantity chunks
    exact Or.inl ⟨v, t', actual, by simpa only [castWidth_eq_cast (Nat.mul_comm _ _)] using post⟩
  · obtain ⟨z, bad, pref, trace, a, ha, mem⟩ := memSingleSet_fault_taken_with_terminal
      (fun z => EventsPrefix t z ∧ dataVATraceV2 (eventDelta t z) = [] ∧
        ∃ a ∈ (translate c (memOf t) (accessOf acc true) va).alts, z.mem = applyUpdate c.ee t.mem a.update)
      t va n acc true false value width quantity memory.lse2 memory.noMTE2
      (abort_terminal (n := n) hW ha64 h scope host (.inl gpr) true faults)
    exact Or.inr ⟨z, bad, pref, trace, a, ha, mem, faults a ha⟩

end IsaWitness.Std.Translate.Proof
