/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.FaultWalkV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.NoSveTraceEq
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
public theorem abort_terminalV3 (hW : WriteFpOK W) (a64 : sX.regs.PSTATE.nRW = 0#1)
    (inv : ExecInvW W sX s) (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (kind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (al : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∀ x, Frame s x → ∃ ad u,
      AArch64_TranslateAddress va acc al n x = .ok ad u ∧ IsFault ad = true ∧
      ∃ t, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) t ∧
        EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
        ∃ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts, t.mem = applyUpdate c.ee s.mem alt.update := by
  intro x fr
  have data : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases kind with e | e <;> rw [e] <;> rfl
  obtain ⟨ad, u, tr, bad, t, ab, _⟩ := translateData_fault_taken_mem (n := n) scope kind al faults
    (readAbort_entry hW a64 inv al scope data) x fr
  exact ⟨ad, u, tr, bad, t, ab, fault_walkV3 inv scope host data fr tr bad ab⟩


public theorem noSveData_of_traceNilV3 {s t : State} (h : dataVATraceV3 (eventDelta s t) = []) :
    NoSveData s t := by
  have hl := dataVATraceV3_length (eventDelta s t)
  rw [h, List.length_nil] at hl
  have h2 : dataVATraceV2 (eventDelta s t) = [] := List.length_eq_zero_iff.mp (by omega)
  exact noSveData_of_traceEq (h.trans h2.symm)

/-- A single-quantity plain store aborts before its first data byte. -/
public theorem store_quantity_abortV3 (hW : WriteFpOK W) (a64 : sX.regs.PSTATE.nRW = 0#1)
    (inv : ExecInvW W sX s) (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (store : StoreAcc acc) (memory : MemPremises s)
    (whole : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false) (v : BitVec (n * 8))
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∃ t, (Mem.Call.write va n acc v).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ∃ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        t.mem = applyUpdate c.ee s.mem alt.update := by
  have ht := abort_terminalV3 (n := n) hW a64 inv scope host store.gpr (IsAligned__1 va n) faults
  have res := memSet2_data_quantity_fault_taken_with_terminal (terminal := fun t =>
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
    ∃ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts, t.mem = applyUpdate c.ee s.mem alt.update)
    scope store memory whole v false width quantity little
    ht
  have wrapper : (Mem.Call.write va n acc v).run s = Mem_set__2 va n acc false false v s := by
    change Mem_set va n acc v s = _
    unfold Mem_set
    simp only [Sail.BitVec.castWidth_eq]
  rw [wrapper]
  exact res

/-- A single-quantity plain load aborts before its first data byte. -/
public theorem read_quantity_abortV3 (hW : WriteFpOK W) (a64 : sX.regs.PSTATE.nRW = 0#1)
    (inv : ExecInvW W sX s) (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (load : DataLoadAcc acc) (memory : MemPremises s)
    (whole : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∃ t, (Mem.Call.read va n acc).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ∃ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        t.mem = applyUpdate c.ee s.mem alt.update := by
  have ht := abort_terminalV3 (n := n) hW a64 inv scope host load.data (IsAligned__1 va n) faults
  exact memRead_quantity_fault_taken_with_terminal (terminal := fun t =>
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
    ∃ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts, t.mem = applyUpdate c.ee s.mem alt.update)
    memory width whole (readAlignmentGuard_of_unordered scope load memory unordered) quantity ht
end IsaWitness.Std.Leak
