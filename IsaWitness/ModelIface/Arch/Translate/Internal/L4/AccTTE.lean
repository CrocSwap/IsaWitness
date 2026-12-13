/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt
public import IsaWitness.ModelIface.Arch.Exception.Feat

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.Translate.Proof

set_option autoImplicit false

private theorem ttwMpam_eq_gpr : GenMPAMcurEL .AccessType_TTW = GenMPAMcurEL .AccessType_GPR := rfl

private theorem frame_bump (site : Nat) (s : State) : Frame s (bumpState site s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem frame_skip (sites : List Nat) (s : State) : Frame s (skipState sites s) := by
  induction sites generalizing s with
  | nil => exact Frame.refl s
  | cons site sites ih => exact (frame_bump site s).trans (ih (bumpState site s))

/-- The descriptor-update access descriptor (before the hardware AF/DB compare-and-swap) is built
without error in
AArch64 EL0, preserving the frame: the same `NewAccDesc` TTW path as ct-1's `accTTW_el0_frame`. -/
theorem accTTE_el0_frame {s0 : State} (el : s0.regs.PSTATE.EL = EL0)
    (width : s0.regs.PSTATE.nRW = 0#1)
    (hasEL0 : featureAt s0.regs .FEAT_AA64EL0 = true)
    (above : noAArch32Above s0.regs) (security : SecurityEncodingValid s0.regs)
    (acc : AccessDescriptor) :
    RegsFrameOk (CreateAccDescTTEUpdate acc) s0 := by
  intro s hs
  have hel : s.regs.PSTATE.EL = EL0 := hs ▸ el
  have hwidth : s.regs.PSTATE.nRW = 0#1 := hs ▸ width
  have h64 : featureAt s.regs .FEAT_AA64EL0 = true := hs ▸ hasEL0
  have h32 : noAArch32Above s.regs := hs ▸ above
  have hsec : SecurityEncodingValid s.regs := hs ▸ security
  let s1 := bumpState 769 s
  let s2 := skipState (security0Sites s.regs) s1
  have reg2 : s2.regs = s.regs := by simp [s2, s1, skipState_regs, bump_regs]
  change Runs (CreateAccDescTTEUpdate acc) s (fun _ => Frame s)
  unfold CreateAccDescTTEUpdate NewAccDesc
  apply Runs.bind
  apply Runs.bind
  refine ⟨adDraw s, s1, (bind_okS (occLabel_run 769 s)).trans (adDraw_eq s), ?_⟩
  apply Runs.bind
  refine ⟨s.regs.PSTATE, s1, rfl, ?_⟩
  apply Runs.bind
  refine ⟨s.regs.PSTATE, s1, rfl, ?_⟩
  apply Runs.bind
  refine ⟨security0 s.regs, s2, securityStateAtEL_run' _ hel s1 h32 hsec, ?_⟩
  rw [ttwMpam_eq_gpr]
  apply Runs.bind
  refine ⟨mpamGPR0 s.regs, _, genMpamCur_run s.regs s2 reg2 hel h32 h64 hsec hwidth, ?_⟩
  apply Runs.pure
  apply Runs.pure
  exact ((frame_bump 769 s).trans (frame_skip _ s1)).trans (frame_skip _ s2)

/-- `CreateAccDescTTEUpdate` frames under the L4 hypotheses (execution state from `L4Hyp.exec`, RME
  off). -/
theorem accTTE_ok {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams} (H : L4Hyp s s0 va
    c wp0 w)
    (acc : AccessDescriptor) : RegsFrameOk (CreateAccDescTTEUpdate acc) s0 := by
  obtain ⟨el, nrw, a64, a32⟩ := H.exec
  have hrme : featureAt s0.regs .FEAT_RME = false := by
    have h := H.facts.rme
    rw [← H.regs]
    unfold runVal HaveRME at h
    rw [Exception.isFeatureImplemented_run] at h
    simpa using h
  exact accTTE_el0_frame el nrw a64 a32 (fun h => absurd (hrme ▸ h) (by decide)) acc

end IsaWitness.Std.Translate.Proof
