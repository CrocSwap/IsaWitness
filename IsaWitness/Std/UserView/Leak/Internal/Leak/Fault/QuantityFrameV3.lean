/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.QuantityV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.QuantityFrame
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.TerminalConfig
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.FaultFrame
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.AbortTerminal
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryStoreTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {W : Footprint} {sX s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}

/-- The error continuation shared by loads and stores. -/
public theorem abort_terminal_cfgV3
    (inv : ExecInvW W sX s) (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (kind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (al : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∀ x, Frame s x → ∃ ad u,
      AArch64_TranslateAddress va acc al n x = .ok ad u ∧ IsFault ad = true ∧
      ∃ t, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) t ∧
        (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
        ∃ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts, t.mem = applyUpdate c.ee s.mem alt.update := by
  intro x fr
  have data : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases kind with e | e <;> rw [e] <;> rfl
  have entry : DataAbortEntryWith (fun t => ∀ q, cfgAt t q = cfgAt s q) s acc := by
    intro addr fault before shape access regs
    exact dataAbort_cfg inv addr acc data fault before shape access regs scope host
  obtain ⟨ad, u, tr, bad, t, ab, cfg⟩ := translateData_fault_taken_with_terminal (n := n) scope kind al faults entry x fr
  exact ⟨ad, u, tr, bad, t, ab, cfg, fault_walkV3 inv scope host data fr tr bad ab⟩

public theorem store_quantity_frameV3
    (inv : ExecInvW W sX s) (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (store : StoreAcc acc) (memory : MemPremises s)
    (whole : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false) (v : BitVec (n * 8))
    (sep : DescDisjoint s ∨ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).reads = [])
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∃ t, (Mem.Call.write va n acc v).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s q = some b := by
  have ht := abort_terminal_cfgV3 (n := n) inv scope host store.gpr (IsAligned__1 va n) faults
  have res := memSet2_data_quantity_fault_taken_with_terminal (terminal := fun t =>
    (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
    ∃ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts, t.mem = applyUpdate c.ee s.mem alt.update)
    scope store memory whole v false width quantity little
    ht
  have wrapper : (Mem.Call.write va n acc v).run s = Mem_set__2 va n acc false false v s := by
    change Mem_set va n acc v s = _
    unfold Mem_set
    simp only [Sail.BitVec.castWidth_eq]
  rw [wrapper]
  obtain ⟨t, ab, cfg, pref, trace, a, ha, mem⟩ := res
  refine ⟨t, ab, pref, trace, ?_⟩
  intro q b seen
  have data : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    rcases store.gpr with e | e <;> unfold accessOf <;> rw [e] <;> rfl
  exact single_frame scope.cfg data sep ha mem (cfg q) seen

/-- A single-quantity plain load aborts before its first data byte. -/
public theorem read_quantity_frameV3
    (inv : ExecInvW W sX s) (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (load : DataLoadAcc acc) (memory : MemPremises s)
    (whole : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (sep : DescDisjoint s ∨ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).reads = [])
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∃ t, (Mem.Call.read va n acc).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s q = some b := by
  have ht := abort_terminal_cfgV3 (n := n) inv scope host load.data (IsAligned__1 va n) faults
  have res := memRead_quantity_fault_taken_with_terminal (terminal := fun t =>
    (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
    ∃ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts, t.mem = applyUpdate c.ee s.mem alt.update)
    memory width whole (readAlignmentGuard_of_unordered scope load memory unordered) quantity ht
  obtain ⟨t, ab, cfg, pref, trace, a, ha, mem⟩ := res
  refine ⟨t, ab, pref, trace, ?_⟩
  intro q b seen
  have data : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    rcases load.data with e | e <;> unfold accessOf <;> rw [e] <;> rfl
  exact single_frame scope.cfg data sep ha mem (cfg q) seen
end IsaWitness.Std.Leak
