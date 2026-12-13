/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySecurityFullFrame

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem el2Enabled_haveEL (s : State) (h : (el2Enabled s).1 = true) :
    haveEL s.regs EL2 = true := by
  cases available : haveEL s.regs EL2
  · simp [el2Enabled, available] at h
  · rfl

/-- A64 EL0 exception entry at a routed higher level the model implements. -/
theorem exceptionEntry_ctx_of_available (s before : State) (same : Drive.Same s before)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (target : BitVec 2) (levelNotZero : target ≠ EL0) (available : haveEL s.regs target = true)
    (targetEnabled : target = EL2 → (el2Enabled s).1 = true) :
    Iesb.EntryCtx target before := by
  have enabled (targetIs2 : target = EL2) : (el2Enabled before).1 = true :=
    (el2Enabled_congr s before same.1 user.noAArch32Above.2.2).trans
      (targetEnabled targetIs2)
  have no32 : noAArch32Above before.regs := same.1 ▸ user.noAArch32Above
  refine ⟨?_, ?_, ?_, levelNotZero, same.1 ▸ user.aarch64, ?_, ?_, ?_⟩
  · change HaveEL target before = .ok true before
    rw [IsaWitness.Std.Regime.haveEL_run, same.1, available]
  · have frame := elUsing_frame target before
    refine ⟨(elUsing target before).2, ?_, frame.1, frame.2.1, frame.2.2.2.2.2.2, frame.2.2.1⟩
    rw [elUsing_run _ _ levelNotZero, elUsing_false _ _ no32 levelNotZero]
  · rw [same.1, user.el0]
    exact Nat.zero_le _
  · change Halted () before = .ok false before
    rw [halted_run, same.1, halted]
  · exact Or.inl (by
      unfold HaveTME
      simpa only [show featureAt before.regs .FEAT_TME = false from same.1 ▸ noTme]
        using isFeatureImplemented_query .FEAT_TME before)
  · obtain ⟨value, final, ran⟩ :=
      securityAtEL_noRme_ok target before (same.1 ▸ noRme) no32 enabled
    have frame := Iesb.securityAt_frame target before
    rw [ran] at frame
    simp only [stateOf] at frame
    exact ⟨value, final, ran, congrArg (·.1) frame, congrArg (·.2.1) frame,
      congrArg (·.2.2.1) frame, congrArg (·.2.2.2) frame⟩

/-- Ordinary A64 EL0 exception entry at a routed, available EL1 or EL2 target. -/
theorem exceptionEntry_ctx_of_halted (s before : State) (same : Drive.Same s before)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (target : BitVec 2) (targetLevels : target = EL1 ∨ target = EL2)
    (targetEnabled : target = EL2 → (el2Enabled s).1 = true) :
    Iesb.EntryCtx target before := by
  apply exceptionEntry_ctx_of_available s before same user halted noRme noTme target ?_ ?_
    targetEnabled
  · rcases targetLevels with level | level <;> rw [level] <;> decide
  · rcases targetLevels with level | level
    · rw [level]
      rfl
    · rw [level]
      exact el2Enabled_haveEL s (targetEnabled level)

end IsaWitness.Std.UserView.Decode
