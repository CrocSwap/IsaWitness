/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

private theorem sameVheShape {s t : State} (shape : VheWitnessShape s) (same : t.regs = s.regs) :
    VheWitnessShape t :=
  ⟨same.symm ▸ shape.hardware, same.symm ▸ shape.hcr, same.symm ▸ shape.tcr,
    same.symm ▸ shape.sctlr, same.symm ▸ shape.mair, fun bits known => same.symm ▸ shape.scr bits known⟩

private theorem reportAfterPAC (code : BitVec 2) (s t : State)
    (same : Register.RC.set (Register.RC.get s.regs) t.regs = s.regs)
    (user : Debug.UserCtx s) (running : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, AArch64_PACFailException code t = .error (.User (.Error_ExceptionTaken ())) final := by
  let restored : State := {t with regs := Register.RC.set (Register.RC.get s.regs) t.regs}
  have regs : restored.regs = s.regs := same
  have context : Debug.UserCtx t := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := userCtx_congr user regs
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have halt : haltedAt t.regs = false := (show haltedAt restored.regs = false from regs.symm ▸ running)
  have catchQuiet : CatchQuiet t := (show CatchQuiet restored from by unfold CatchQuiet at *; rwa [regs])
  have encoding : ThisInstrA64 t.regs := thisInstrA64_iff.2 (show
    (Register.«__ThisInstrEnc».get restored.regs) = .__A64 from regs.symm ▸ (thisInstrA64_iff.1 latch))
  have profile : MatchesChipFull gb10 t.regs := (show MatchesChipFull gb10 restored.regs from regs.symm ▸ matched)
  exact gb10_pacFail_taken code t context halt catchQuiet encoding profile

/-- On the released VHE translation configuration, the selected GB10
authentication computation returns its pointer or completes the actual
PAC-failure entry. -/
theorem gb10_auth_vhe_outcome (ptr modifier : BitVec 64) (key : BitVec 128) (keyNumber : BitVec 1) (s : State)
    (user : Debug.UserCtx s) (running : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)) (ns : NonSecureCycle s.regs) :
    ∃ final, (∃ value, Auth ptr modifier key false keyNumber false s = .ok value final) ∨
      Auth ptr modifier key false keyNumber false s = .error (.User (.Error_ExceptionTaken ())) final := by
  have features := matchesChip_of_full shape.hardware.full
  refine auth_instr_of_bottom ptr modifier key keyNumber s user 48 (by decide) (by decide)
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
    exact reportAfterPAC (0#1 +++ keyNumber) s t restored user running quiet latch shape.hardware.full


end IsaWitness.Chip.GB10
end
