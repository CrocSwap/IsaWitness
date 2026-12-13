/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePre
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame

@[expose] public noncomputable section
/-!
# IsaWitness.ModelIface.Arch.Debug.Internal.Off.SpePostOfPre

NEW (SPRINT-90, D786, cycle-design): the `SpePost.Facts` instance from `SpePre.Facts`. The proofs
are the arch/mi-p `Arch.Debug.Internal.Off.SpePost` proofs verbatim, with `spePre_quiet` taken
from the landed `SpePre.Facts` class instead of the unlanded `SpePre` proof module.
-/
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Debug.Off
set_option autoImplicit false

/-- With no sample in flight the post-execution hook returns immediately. -/
theorem spePost_idle_run' (s : State) (idle : Register.SPESampleInFlight.get s.regs = false) :
    SPEPostExecution () s = .ok () s := by
  have sample : ArmFull.readReg Register.SPESampleInFlight s = .ok false s := by
    change EStateM.Result.ok (Register.SPESampleInFlight.get s.regs) s = _
    rw [idle]
  unfold SPEPostExecution
  simp only [Bind.bind, EStateM.bind, sample, Bool.false_eq_true, ite_false, Pure.pure,
      EStateM.pure]

/-- With SPE off and idle, both execution-boundary hooks are quiet. -/
theorem speHooks_off' [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts] :
    SpeHooksOffStmt := by
  intro s h
  exact ⟨IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts.spePre_quiet s h,
    s, spePost_idle_run' s h.speIdle, rfl, rfl, rfl, rfl, by footprint_frame⟩

instance [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts] :
    IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts where
  speHooks_off := speHooks_off'
  spePost_idle_run := spePost_idle_run'

end IsaWitness.Std.Debug.Off
