/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Arch.Memory.Internal.ExclusiveMonitor

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false

namespace IsaWitness.Std.Mem

/-- Successful, naturally aligned LSE data transfers through the memory call
interface. The postcondition describes both a write and a failed comparison. -/
theorem atomicCallPlan_holds :
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) (n : Nat)
    (compare operand : BitVec (8 * n)),
    InScope s va acc c → Store.Atomic.AtomicAcc acc →
    featureAt s.regs .FEAT_MTE2 = false →
    featureAt s.regs .FEAT_MTE_STORE_ONLY = false →
    LdstKit.bigEnd s.regs = false →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) →
    IsAligned__1 va (n : Int) = true →
    (∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        Store.Atomic.DataChunk (applyUpdate c.ee s.mem alt.update) pa n) →
    Runs (Call.atomic va compare operand acc).run s
      (Store.Atomic.AtomicPost c va acc compare operand s) := by
  intro s va acc c n compare operand scopeOk desc mte storeOnly little width aligned chunks
  exact Store.Atomic.memAtomic_plan compare operand scopeOk desc mte storeOnly little width aligned
      chunks

/-- The reservation calls, including the translation, fault and oracle behavior
given by the corresponding model cuts. -/
theorem exclusiveMonitorCalls_holds (va : BitVec 64) (size : Int) :
    (Call.setExclusive va size).run = ExclusiveMonitor.setMonitor va size ∧
    (Call.exclusivePass va size).run = ExclusiveMonitor.passMonitor va size :=
  ⟨ExclusiveMonitor.setExclusiveMonitors_run va size,
    ExclusiveMonitor.exclusiveMonitorsPass_run va size⟩


end IsaWitness.Std.Mem
