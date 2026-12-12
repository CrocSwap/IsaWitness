/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.QuantityFrameV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutSingle
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.Arch.Memory.Internal.CallPlan
import IsaWitness.Std.Arch.Memory.Internal.LoadRead2
open IsaWitness.Std.Leak IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

public theorem single_quantity_readV3 {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (dataAcc : DataLoadAcc acc)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (quantity : inQuantity16 va n) (memory : MemPremises s)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    {z : State} (ab : Mem_read__2 va n acc false false s = .error (.User (.Error_ExceptionTaken ())) z) :
    EventsPrefix s z ∧ dataVATraceV3 (eventDelta s z) = [] ∧
      ∀ q b, el0ReadByte? z q = some b → el0ReadByte? s q = some b := by
  have data : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold accessOf
    rcases dataAcc.data with kind | kind <;> rw [kind] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (IsAligned__1 va n)) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have readyChunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee s.mem selected.update).get? (pa + i)).isSome := by
      intro selected hmem
      rw [singleton, List.mem_singleton] at hmem
      subst selected
      have covered := backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
      exact ⟨pa, attrs, ng, gp, outcome, covered.1, covered.2.1, covered.2.2⟩
    obtain ⟨value, final, completed, post⟩ :=
      memRead2_quantitySingle_run false scope dataAcc memory width quantity noHalves little
        (by intro ordered; rw [notOrdered] at ordered; cases ordered) readyChunks
    rw [ab] at completed
    cases completed
  · obtain ⟨t, bad, frame⟩ := read_quantity_frameV3 inv scope host dataAcc memory noHalves width quantity notOrdered (.inl sep) faults
    change Mem_read va n acc s = _ at bad
    rw [memRead_eq va n acc width, memReadPair_model va n acc false width] at bad
    rw [ab] at bad
    cases bad
    exact frame

public theorem single_quantity_writeV3 {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    {z : State} (ab : Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ())) z) :
    EventsPrefix s z ∧ dataVATraceV3 (eventDelta s z) = [] ∧
      ∀ q b, el0ReadByte? z q = some b → el0ReadByte? s q = some b := by
  have data : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold accessOf
    rcases store.gpr with kind | kind <;> rw [kind] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (IsAligned__1 va n)) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected hmem
      rw [singleton, List.mem_singleton] at hmem
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome, ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases aligned : isAligned va n
    · have modelAligned := isAligned1_false va n width aligned
      obtain ⟨_, final, completed, post⟩ := memSet2_unalignedQ_run false value scope store memory width aligned quantity
        little (by simpa only [modelAligned] using chunks) noHalves
      rw [ab] at completed
      cases completed
    · have modelAligned : IsAligned__1 va n = true :=
        isAligned1_of va n (by omega) (by unfold isAligned at aligned; simpa using aligned)
      obtain ⟨_, final, completed, post⟩ := memSet2_alignedTransfer_run false false value scope store.gpr
        store.plain.2.1 memory width aligned quantity (by simp)
        little (by simpa only [modelAligned] using chunks) noHalves
      rw [ab] at completed
      cases completed
  · obtain ⟨t, bad, frame⟩ := store_quantity_frameV3 inv scope host store memory noHalves width quantity little value (.inl sep) faults
    change Mem_set va n acc value s = _ at bad
    simp only [Mem_set, Sail.BitVec.castWidth_eq] at bad
    rw [ab] at bad
    cases bad
    exact frame

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Leak
open IsaWitness.Std.Translate.Proof
public section
/-- **Single-copy store abort**: no byte written. -/
theorem memSingle_store_abortCutV3 {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    {z : State} (ab : Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ())) z) :
    NoSveData s z ∧ MemFaultCutV3 s z [(true, va, n)] 0 [] ∧ 0 < (accBytes [(true, va, n)]).length := by
  have ns := noSveData_of_traceNilV3 (single_quantity_writeV3 scope store memory noHalves value width quantity little ram inv host sep ab).2.1
  exact ⟨ns, (memSingle_store_abortCut scope store memory noHalves value width quantity little ram inv host sep ab).toV3 ns⟩

/-- **Single-copy load abort**: no byte read, memory unchanged in the EL0 view. -/
theorem memSingle_load_abortCutV3 {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (dataAcc : DataLoadAcc acc)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (quantity : inQuantity16 va n) (memory : MemPremises s)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    {z : State} (ab : Mem_read__2 va n acc false false s = .error (.User (.Error_ExceptionTaken ())) z) :
    NoSveData s z ∧ MemFaultCutV3 s z [(false, va, n)] 0 [] ∧ 0 < (accBytes [(false, va, n)]).length := by
  have ns := noSveData_of_traceNilV3 (single_quantity_readV3 scope noHalves width dataAcc notOrdered quantity memory little backed inv host sep ab).2.1
  exact ⟨ns, (memSingle_load_abortCut scope noHalves width dataAcc notOrdered quantity memory little backed inv host sep ab).toV3 ns⟩

end

end IsaWitness.Std.Leak
