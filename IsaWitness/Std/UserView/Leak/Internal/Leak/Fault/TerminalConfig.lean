/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.AbortConfig
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.FaultWalk
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {W : Footprint} {sX s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}

/-- The error continuation shared by loads and stores. -/
public theorem abort_terminal_cfg
    (inv : ExecInvW W sX s) (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (kind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (al : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∀ x, Frame s x → ∃ ad u,
      AArch64_TranslateAddress va acc al n x = .ok ad u ∧ IsFault ad = true ∧
      ∃ t, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) t ∧
        (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [] ∧
        ∃ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts, t.mem = applyUpdate c.ee s.mem alt.update := by
  intro x fr
  have data : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases kind with e | e <;> rw [e] <;> rfl
  have entry : DataAbortEntryWith (fun t => ∀ q, cfgAt t q = cfgAt s q) s acc := by
    intro addr fault before shape access regs
    exact dataAbort_cfg inv addr acc data fault before shape access regs scope host
  obtain ⟨ad, u, tr, bad, t, ab, cfg⟩ := translateData_fault_taken_with_terminal (n := n) scope kind al faults entry x fr
  exact ⟨ad, u, tr, bad, t, ab, cfg, fault_walk inv scope host data fr tr bad ab⟩
end IsaWitness.Std.Leak
