/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairQuantity
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairAlignedCross
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairQuantity
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairAlignedCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreData
import IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import IsaWitness.Std.Arch.Memory.Internal.MemSet2
import IsaWitness.Std.Model.Regime

public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.QuantityFrame
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.QuantityFrame
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
open IsaWitness.Std.Leak IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

public theorem pair_quantity_read {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false) (memory : MemPremises s)
    (width : n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    {z : State} (ab : Mem_read__2 va n acc true false s = .error (.User (.Error_ExceptionTaken ())) z) :
    EventsPrefix s z ∧ dataVATraceV2 (eventDelta s z) = [] ∧
      ∀ q b, el0ReadByte? z q = some b → el0ReadByte? s q = some b := by
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have notFetch : (accessOf acc (isAligned va (n / 2))).fetch = false := by
    rcases data.data with e | e <;> unfold accessOf <;> rw [e] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (isAligned va (n / 2))) va notFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            ∀ i < n, ((applyUpdate c.ee s.mem selected.update).get? (pa + i)).isSome := by
      intro selected hmem
      rw [singleton, List.mem_singleton] at hmem
      subst selected
      obtain ⟨ordinary, wrap, bytes⟩ := ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
      exact ⟨pa, attrs, ng, gp, outcome, ordinary, wrap, bytes⟩
    obtain ⟨value, final, completed, post⟩ := memRead2_quantity_run (pair := true) (hi := false) scope data memory
      size (fun _ => width) quantity (aligned := isAligned va (n / 2)) rfl noHalves little chunks
      (by rw [unordered]; intro impossible; cases impossible)
    rw [ab] at completed
    cases completed
  · let stop := fun t => (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [] ∧
      ∃ a ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts, t.mem = applyUpdate c.ee s.mem a.update
    have ht := abort_terminal_cfg (n := n) inv scope host data.data (isAligned va (n / 2)) faults
    obtain ⟨t, bad, cfg, pref, tr, a, ha, mem⟩ := memRead2_data_quantity_fault_taken_with_terminal
      (terminal := stop) memory size noHalves true (by
        intro u fr
        simpa only [ite_true, pairAlign width] using
          (readAlignGate scope data memory fr.1 (n := n) (va := va)
            (aligned := isAligned va (n / 2)) (by rw [unordered]; intro h; cases h))) quantity
      (by simpa only [ite_true, pairAlign width] using ht)
    rw [ab] at bad
    cases bad
    exact ⟨pref, tr, fun q _ seen => single_frame scope.cfg notFetch (.inl sep) ha mem (cfg q) seen⟩

public theorem pair_quantity_write {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s) (value : BitVec (n * 8))
    (width : n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    {z : State} (ab : Mem_set__2 va n acc true false value s = .error (.User (.Error_ExceptionTaken ())) z) :
    EventsPrefix s z ∧ dataVATraceV2 (eventDelta s z) = [] ∧
      ∀ q b, el0ReadByte? z q = some b → el0ReadByte? s q = some b := by
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have notFetch : (accessOf acc (isAligned va (n / 2))).fetch = false := by unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (isAligned va (n / 2))) va notFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
    have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected hmem
      rw [singleton, List.mem_singleton] at hmem
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome, ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases aligned : isAligned va (n / 2)
    · obtain ⟨_, final, completed, post⟩ := memSet2_unalignedPairQ_run false value scope store memory
        width aligned quantity little (by simpa only [aligned] using chunks) noHalves
      rw [ab] at completed
      cases completed
    · have natural : va.toNat % (n / 2) = 0 := by unfold isAligned at aligned; simpa using aligned
      obtain ⟨_, final, completed, post⟩ := memSet2_pairQ_run false value scope store memory
        width natural quantity little (by simpa only [aligned] using chunks) noHalves
      rw [ab] at completed
      cases completed
  · let stop := fun t => (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [] ∧
      ∃ a ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts, t.mem = applyUpdate c.ee s.mem a.update
    have ht := abort_terminal_cfg (n := n) inv scope host store.gpr (isAligned va (n / 2)) faults
    obtain ⟨t, bad, cfg, pref, tr, a, ha, mem⟩ := memSet2_data_quantity_fault_taken_with_terminal
      (terminal := stop) scope store memory (by rw [gpr]; rfl) value true size quantity little
      (by simpa only [ite_true, pairAlign width] using ht)
    rw [ab] at bad
    cases bad
    exact ⟨pref, tr, fun q _ seen => single_frame scope.cfg notFetch (.inl sep) ha mem (cfg q) seen⟩

end IsaWitness.Std.Translate.Proof
