/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseFpEntryOutcome
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacAuthFrame
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.PacCycleReady
import all IsaWitness.Chip.GB10.PacAuthLiveness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Chip.Discharge
public import IsaWitness.Chip.GB10.PacVheWalk
public import IsaWitness.Chip.GB10.PacExceptionLiveness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacAddressQueries
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacAuthCore
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

theorem gb10_pacFail_epilogue (code : BitVec 2) (s : State) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ u, AArch64_PACFailException code s = .error (.User (.Error_ExceptionTaken ())) u ∧ CycleEpilogueReady u := by
  have step := ((cycleExecReady_iff s).1 phase).1
  obtain ⟨_, before, ⟨record, kind, noPa, rfl⟩, same, routed⟩ := pacFail_handoff code s step.user
  let guard := (Register.HCR_EL2.get s.regs).getLsbD 27
  let target := undefTarget (el2Enabled s).1 guard
  have levels : target = EL1 ∨ target = EL2 ∨ target = EL3 := by
    rw [show target = (if (el2Enabled s).1 && guard then EL2 else EL1) from undefTarget_eq _ _]
    split <;> simp
  have enable (at2 : target = EL2) : (el2Enabled s).1 = true := by
    exact undefTarget_el2 _ _ at2
  obtain ⟨u, actual, epilogue⟩ := gb10_routedEntry_outcome target record s before same phase latch matched
    levels enable ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
  exact ⟨u, routed.trans actual, epilogue⟩

theorem gb10_pacTrapEL3_epilogue (s : State) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    ∃ u, TrapPACUse EL3 s = .error (.User (.Error_ExceptionTaken ())) u ∧ CycleEpilogueReady u := by
  obtain ⟨step, ns⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨_, before, ⟨record, kind, noPa, rfl⟩, same, routed⟩ :=
    pacTrap_handoff EL3 s step.user.el0 (by decide) ns.2.1
  obtain ⟨u, actual, epilogue⟩ := gb10_routedEntry_outcome EL3 record s before same phase latch matched
    (.inr (.inr rfl)) (by intro h; cases h) ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
  exact ⟨u, routed.trans actual, epilogue⟩

theorem gb10_auth_vhe_framed (ptr modifier : BitVec 64) (key : BitVec 128) (keyNumber : BitVec 1) (s : State)
    (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)) (ns : NonSecureCycle s.regs) :
    ∃ final, (∃ value, Auth ptr modifier key false keyNumber false s = .ok value final ∧ CycleExecReady final) ∨
      (Auth ptr modifier key false keyNumber false s = .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final) := by
  have user := ((cycleExecReady_iff s).1 phase).1.user
  have features := matchesChip_of_full shape.hardware.full
  obtain ⟨final, returned | taken⟩ := (show ∃ final, (∃ value, Auth ptr modifier key false keyNumber false s = .ok value final ∧
      Register.RC.set (Register.RC.get s.regs) final.regs = s.regs) ∨
      (Auth ptr modifier key false keyNumber false s = .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final) from by
    refine auth_instr_framed_of_bottom ptr modifier key keyNumber s user 48 (by decide) (by decide)
      (featureAt_of_commonFeature features (f := .FEAT_PACIMP) (by decide))
      (featureAt_of_commonFeature features (f := .FEAT_PACQARMA3) (by decide))
      (featureAt_of_commonFeature features (f := .FEAT_PAuth2) (by decide))
      (featureAt_of_commonFeature features (f := .FEAT_FPACCOMBINE) (by decide)) ?_ ?_ ?_ ?_
    · intro t same
      obtain ⟨value, u, ran, regs⟩ := effectiveTBI_el0_returns ptr t (same.symm ▸ user.noAArch32Above)
      exact ⟨value, u, ran, regs.trans same⟩
    · intro t same
      obtain ⟨u, ran, regs⟩ := effectiveMTX_instr_el0 ptr t (same.symm ▸ user.noAArch32Above)
      exact ⟨u, ran, regs.trans same⟩
    · intro t same
      obtain ⟨u, ran, regs⟩ := gb10_bottomPACBit_48 _ t (userCtx_congr user same)
        (sameVheShape shape same) (same.symm ▸ t1sz) (same.symm ▸ ns)
      exact ⟨u, ran, regs.trans same⟩
    · intro t restored
      have phaseT := cycleExecReady_of_authFrame s t phase restored
      let r := Register.RC.set (Register.RC.get s.regs) t.regs
      have equal : r = s.regs := restored
      have encR : ThisInstrA64 r := equal.symm ▸ latch
      have matchR : MatchesChipFull gb10 r := equal.symm ▸ shape.hardware.full
      exact gb10_pacFail_epilogue _ t phaseT (thisInstrA64_iff.2 ((thisInstrA64_iff (r := r)).1 encR)) matchR)
  · obtain ⟨value, actual, restored⟩ := returned
    exact ⟨final, .inl ⟨value, actual, cycleExecReady_of_authFrame s final phase restored⟩⟩
  · exact ⟨final, .inr taken⟩

end IsaWitness.Chip.GB10
end
