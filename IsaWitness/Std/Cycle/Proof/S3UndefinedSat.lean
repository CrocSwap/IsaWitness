/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Undefined
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
public import IsaWitness.Std.Forms.AddSubImm.Bundle
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm

/-! Satisfiability of `undefined_entry`'s hypotheses on the pilot reference state (ADD-immediate form). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Forms.AddSubImm

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Satisfiability of the hypotheses of `undefined_entry`: the pilot state, the ADD-immediate form and an
UNDEFINED error. -/
theorem undefined_entry_sat :
    ∃ (f : Form) (s : State) (ex : exception), CycleExecReady s ∧ UserReady f s ∧
      CycleSynchronousEntryConfig s.regs ∧ KernelMaintainedCfg s.regs ∧
      (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true := by
  have hReady := witState_userReadyCycle witMemMapped
  have nonSecure : NonSecureCycle (witState witMemMapped).regs :=
    ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  refine ⟨Add.form, witState witMemMapped, .Error_Undefined (),
    (cycleExecReady_iff _).2 ⟨witState_stepReady witMemMapped, nonSecure⟩, ?_, witRegs_syncCfg,
    witRegs_kernelCfg, rfl⟩
  exact {
    el0 := hReady.el0
    aarch64 := hReady.aarch64
    aa64el0 := hReady.aa64el0
    seeLt := by
      have hsee : Register.SEE.get (witState witMemMapped).regs < 0 := hReady.seeClean
      have hidx : (Add.form.seeIndex : Int) = 18 := rfl
      omega
    seeGe := fun _ hf => by cases hf
    noAArch32Above := hReady.noAArch32Above
    implementationParameters := hReady.implementationParameters
    securityEncoding := hReady.securityEncoding
    census := hReady.census }

/-- The witness is a genuine instance: the theorem applies to it. -/
example : True := by
  obtain ⟨f, s, ex, phase, ready, controls, kernel, trapped⟩ := undefined_entry_sat
  have _ := undefined_entry f s phase ready controls kernel .__A64 0 ex trapped
  trivial

end


end IsaWitness.Std.Cycle.Proof
