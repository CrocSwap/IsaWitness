/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrRegisterOutcome
public import IsaWitness.Chip.GB10.VheWitness
public import IsaWitness.Std.Forms.System.Immediate
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Chip.GB10.MsrRegisterOutcome
import all IsaWitness.Chip.GB10.MsrKnownKeyLiveness
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.UserView.Decode.SystemPhase IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.Exception
theorem systemPhaseTrap (base : State) (target : BitVec 2) (phase : CycleExecReady base)
    (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base)
    (level : target = EL1 ∨ target = EL2 ∨ target = EL3) :
    FramedAction base (AArch64_SystemAccessTrap target 24) := by
  intro s same
  have phaseS := Decode.cycleExecReady_sameRegs same phase
  have enabled : el2At base.regs = true := by
    have host := vheHostAt shape
    simp only [hostAt, Bool.and_eq_true] at host
    exact host.1.2
  obtain ⟨t, took, done⟩ := systemTrapClasses_ready target 24 s phaseS (same.symm ▸ latch)
    (same.symm ▸ shape.hardware.full) level (fun _ => by
      rw [el2Enabled_at_user s ((cycleExecReady_iff s).1 phaseS).1.user, same]
      exact enabled) (Or.inr (Or.inr rfl))
  refine ⟨cycleDecodeOutcome_of_taken took done, ?_⟩
  intro v u actual
  rw [took] at actual
  cases actual


theorem vheShape_sysSee (s : State) (shape : VheWitnessShape s) :
    VheWitnessShape { s with regs := Register.SEE.set Forms.System.Sys.form.seeIndex s.regs } := by
  refine ⟨?_, shape.hcr, shape.tcr, shape.sctlr, shape.mair, shape.scr⟩
  obtain ⟨core, m, imp, pa, pmu, debug, zero⟩ := shape.hardware
  exact ⟨core, m, imp, pa, pmu, debug, zero⟩
end IsaWitness.Chip.GB10
end
