/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveFetchFacts
public import IsaWitness.Std.Cycle.Proof.S3PartMidRetire
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Cycle.Proof.S3Slice
public import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a

public import IsaWitness.Std.Cycle.RegistryV2.Ready
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Closure.WKeep (W)

open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

/-- Fetch and instruction setup preserve registry readiness for descriptors
with a nonnegative SEE index and no lower floor. -/
public theorem sve_fetch_ready {model : String} {key : RegistryV2.Key model}
    (d : RegistryV2.Descriptor key) (index : 0 ≤ d.seeIndex) (floor : d.seeFloor = none)
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) : RegistryV2.Ready d sX := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨hU4, -⟩ := sve_s4_chain s c acc H H.hnoReset s4 drawn hRF
  obtain ⟨_, _, hRegsF, hStepF, -⟩ := sve_fetchInstr_ok_facts s c acc H H.hnoReset H.noResidual H.hnoIllegal
    H.syncCfg H.nonSecure s4 drawn hRF _ sF hFetch
  obtain ⟨z,runMid,hstep,_⟩ := userMid_details sF .__A64 w hStepF
  rw [hMid] at runMid
  cases runMid
  have tr : ∀ {α : Type} {p : Regs → α}, SetupStable p → p sX.regs = p s4.regs := fun st => by
    have h1 := userMid_stable st sF .__A64 w hStepF hMid
    rw [hRegsF] at h1
    exact h1.trans (st.fetch s4 _)
  have hFI : sX.regs.FeatureImpl = s4.regs.FeatureImpl := tr setupStable_featureImpl
  have hInt : sX.regs.bank_Int = s4.regs.bank_Int := tr setupStable_bIntAll
  have b64 : ∀ k : Bank_BitVec_64, k ≠ .PMCCNTR_EL0 → k ≠ .PMOVSCLR_EL0 → k ≠ .PMOVSSET_EL0 →
      k ≠ .PMICNTR_EL0 → k ≠ .SPESampleEvents → sX.regs.bank_BitVec_64 k = s4.regs.bank_BitVec_64 k :=
    fun k h1 h2 h3 h4 h5 => tr (setupStable_b64 k h1 h2 h3 h4 h5)
  have hsee : Register.SEE.get sX.regs < 0 := by
    change sX.regs.bank_Int .SEE < 0
    rw [hInt]; exact hU4.seeClean
  exact {
    el0 := hstep.user.el0
    aarch64 := hstep.user.aarch64
    aa64el0 := hstep.user.aa64el0
    seeLt := by omega
    seeGe := fun k hk => by rw [floor] at hk; cases hk
    noAArch32Above := hstep.user.noAArch32Above
    implementationParameters := implParams_of_fields hFI hInt hU4.implementationParameters
    securityEncoding := hstep.user.securityEncoding
    census := censusReady_of_fields (r1 := s4.regs) hFI hInt
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      hU4.census }

end IsaWitness.Chip.GB10
