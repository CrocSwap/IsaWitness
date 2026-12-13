/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.SpePre

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Debug.Off
set_option autoImplicit false

/-- With no sample in flight the post-execution hook returns immediately. -/
theorem spePost_idle_run (s : State) (idle : Register.SPESampleInFlight.get s.regs = false) :
    SPEPostExecution () s = .ok () s := by
  have sample : ArmFull.readReg Register.SPESampleInFlight s = .ok false s := by
    change EStateM.Result.ok (Register.SPESampleInFlight.get s.regs) s = _
    rw [idle]
  unfold SPEPostExecution
  simp only [Bind.bind, EStateM.bind, sample, Bool.false_eq_true, ite_false, Pure.pure,
      EStateM.pure]

/-- With SPE off and idle, both execution-boundary hooks are quiet. -/
theorem speHooks_off : SpeHooksOffStmt := by
  intro s h
  exact ⟨spePre_quiet s h, s, spePost_idle_run s h.speIdle, rfl, rfl, rfl, rfl, by footprint_frame⟩

end IsaWitness.Std.Debug.Off
