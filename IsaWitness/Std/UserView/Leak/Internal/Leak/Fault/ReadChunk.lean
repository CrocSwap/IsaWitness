/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.TerminalConfig
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Translate.Defs.Run
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.Leak
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem read_chunk {W : Footprint} {sX s : State} (inv : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (data : DataLoadAcc acc) (quantity : inQuantity16 va n) (memory : MemPremises s)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa { s with mem := applyUpdate c.ee s.mem alt.update }) :
    NormalOrTakenWith (fun t => (∀ q, cfgAt t q = cfgAt s q) ∧
      EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [] ∧
      ∃ a ∈ (translate c (memOf s) (accessOf acc true) va).alts, t.mem = applyUpdate c.ee s.mem a.update)
      (AArch64_MemSingle_read va n acc true) s
      (fun v t => AArch64_MemSingle_read__1 va n acc true false s = .ok v t ∧
        ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee n v t) := by
  have nf : (accessOf acc true).fetch = false := by
    rcases data.data with e | e <;> unfold accessOf <;> rw [e] <;> rfl
  rcases dataTranslation_cases c (memOf s) _ va nf with ⟨a, pa, attrs, ng, gp, one, eq⟩ | bad
  · obtain ⟨v, t, ok, post⟩ := readSingleChunk_run true false scope data memory width
      (fun impossible => False.elim (Bool.false_ne_true impossible)) quantity (by
        intro b hb
        rw [one, List.mem_singleton] at hb
        subst b
        obtain ⟨ram, bound, dom⟩ := backed a (by rw [one]; exact List.mem_singleton_self _) pa attrs ng gp eq
        exact ⟨pa, attrs, ng, gp, eq, ram, bound, fun i hi => Option.isSome_iff_exists.mpr (dom i hi)⟩)
      (fun _ => rfl)
    refine .inl ⟨v, t, ?_, ok, post⟩
    unfold AArch64_MemSingle_read
    simp only [Functor.map, EStateM.map, ok, Sail.BitVec.castWidth_eq]
  · obtain ⟨t, err, cfg, p, empty, mem⟩ := memSingleRead_fault_taken_with_terminal
      (fun t => (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [] ∧
        ∃ a ∈ (translate c (memOf s) (accessOf acc true) va).alts, t.mem = applyUpdate c.ee s.mem a.update)
      s va n acc true false width quantity memory.lse2 memory.noMTE2
      (abort_terminal_cfg (n := n) inv scope host data.data true bad)
    refine .inr ⟨t, ?_, cfg, p, empty, mem⟩
    unfold AArch64_MemSingle_read
    simp only [Functor.map, EStateM.map, err]
end IsaWitness.Std.Translate.Proof
