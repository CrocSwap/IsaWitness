/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SystemTrapLiveness
public import IsaWitness.Std.Forms.System.ImmediateComplete
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoSError
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10
open Forms.System.MsrImmediate
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

private theorem msrImmediateBody_checked (x : Fields) (s : State) (user : Debug.UserCtx s)
    (running : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (body x) s ∧ NoSee (body x s) ∧ AvoidsSErrorAt (body x) s := by
  obtain ⟨final, outcome⟩ := ordinaryBody_outcomes x s user.el0 user.noAArch32Above user.aa64el0
    (gb10_no_tme matched) (featureAt_of_commonFeature (matchesChip_of_full matched)
      (show gb10.commonFeature .FEAT_SME = some false from by decide)) (by
    intro target t same level enabled
    have context := userCtx_congr user same
    have el2 (is2 : target = EL2) : (el2Enabled t).1 = true := by
      rw [SimdAccess.el2EnabledSites t context.noAArch32Above context.aa64el0]
      exact enabled is2
    have available : haveEL t.regs target = true := by
      rcases level with is1 | is2
      · rw [is1]
        rfl
      · rw [is2, SimdAccess.haveEL2_eq _ context.noAArch32Above]
        have available := enabled is2
        unfold SimdAccess.el2At at available
        simp only [Bool.and_eq_true] at available
        exact available.1
    have upper : target ≠ EL0 := by rcases level with is1 | is2 <;> rw [‹target = _›] <;> decide
    exact gb10_systemRegisterTrap_taken target t context (same.symm ▸ running)
      (by unfold CatchQuiet at *; rwa [same]) (same.symm ▸ latch)
      (same.symm ▸ matched) upper available el2)
  rcases outcome with normal | undefined | taken
  · exact ⟨noME_of_ok normal, by rw [normal]; trivial, avoidsSErrorOfOk normal⟩
  · refine ⟨noME_iff.2 ?_, by rw [undefined]; rfl, ?_⟩
    · intro e t failed
      rw [undefined] at failed
      cases failed
      exact ⟨_, rfl⟩
    · intro e t failed
      rw [undefined] at failed
      cases failed
  · refine ⟨noME_iff.2 ?_, by rw [taken]; rfl, ?_⟩
    · intro e t failed
      rw [taken] at failed
      cases failed
      exact ⟨_, rfl⟩
    · intro e t failed
      rw [taken] at failed
      cases failed

/-- The actual MSR immediate word on its PSTATE execution route. Aliases have
a separate SEE retry path. -/
theorem gb10_msrImmediate_pstateOutcomes {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (ordinary : routingError x = none) :
    let action := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have halted : haltedAt after.regs = false :=
    (show haltedAt s.regs = false from haltedAt_of_off off)
  have quiet : CatchQuiet after := catchQuiet_of_off s s off (same_refl' s)
  have latch : ThisInstrA64 after.regs := (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding))
  have checked := msrImmediateBody_checked x after user halted quiet latch matched
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x) after := by
    rw [decode_eq real x s.regs._PC.toNat s ready]
    simp only [routedBody, ordinary]
    rfl
  have bti := (takenBtiEdge_iff after).1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched)
  refine ⟨noME_a64_bti_at (body := body) (sites := []) x s ready off dispatch ⟨checked.1, checked.2.1⟩ bti, ?_⟩
  intro btt
  exact noSError_a64_bti_at (body := body) (sites := []) x s ready off btt dispatch
    (fun _ => ⟨checked.2.2, checked.2.1⟩)

end IsaWitness.Chip.GB10
end
