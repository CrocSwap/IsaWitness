/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3PartTakenBoundImp
public import IsaWitness.Chip.GB10.W11TdccMapped
public import IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.W11TdccRegs
import all IsaWitness.Chip.GB10.W11TdccMapped
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3W11CfgAtoms

/-!
# DISPRES W11 (decisions 278, 334): non-vacuity of the full configuration scope `CfgScope` on GB10

At the mapped GB10 state over `vheWitnessT` (the VHE witness with `MDSCR_EL1 = TDCC`, Linux's initial value), the full
`S3Hyp` and every `CfgScope` atom hold together (EnSPM = 0, PMUSERENR.SW = 0, no S1PIE / S1POE, TDCC = 1), checked by
the kernel. New file only.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Chip.GB10.CycleL2Sat IsaWitness.Chip.GB10.W11TdccL2Sat

namespace IsaWitness.Chip.GB10.W11TdccL2Sat
set_option autoImplicit false
set_option maxRecDepth 20000

/-- `S3HypBase` at the named GB10 mapped state (`ADD X0, X0, #0` fetched; the state of `s3_hyps_sat_mapped_1210`),
canonical inventory. -/
theorem mapped_baseT :
    S3HypBase fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) := by
  obtain ⟨m, k, _, emu, el0, a64, see⟩ := Mapped.st_cfg (u := false)
  obtain ⟨btt, il, ss, ls64, ns⟩ := vhe_regs_new
  obtain ⟨sync, intc⟩ := gb10_entryConfigs (Mapped.st false) m (CycleL2Cfg.gb10_userReadyCycle _ m k emu el0 a64 see)
  have hldx : Cycle.Proof.LdxpOverlap128Word (Mapped.wordAt false) = false := by decide +kernel
  exact
    { ready := CycleL2Cfg.gb10_userReadyCycle _ m k emu el0 a64 see, hacc := Mapped.acc_eq, tr := Mapped.htr,
      witnessed := by
        intro alt halt pa a g p hok f hf; rw [Mapped.wordOf halt hok] at hf; exact Mapped.classified_some_full f hf
      classified := by
        intro alt halt pa a g p hok; rw [Mapped.wordOf halt hok]; exact Mapped.classified_ne
      noResidual := mapped_residuals (u := false)
      noLdxpDefect := by intro alt halt pa a g p hok; rw [Mapped.wordOf halt hok]; exact hldx
      noStep := ss, hnoReset := btt, hnoIllegal := il, syncCfg := sync, intCfg := intc
      ls64Out := fun h => by
        change featureAt vheWitnessT.regs .FEAT_LS64 = true at h; rw [ls64] at h; cases h
      nonSecure := ns, memCfg := Mapped.memPremises
      gcsEnRes0 := fun _ => by
        change _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get vheWitnessT.regs) = 0#1
        exact (gb10ScrGcsEnRes0_iff _).1 (gb10ScrGcsEnRes0_T)
      invCanon := fun _ _ h => h
      ls64Dep := fun h => by
        have hv : featureAt vheWitnessT.regs .FEAT_LS64_V = false := vLs64V
        have ha : featureAt vheWitnessT.regs .FEAT_LS64_ACCDATA = false := vLs64Acc
        change featureAt vheWitnessT.regs .FEAT_LS64_V = true ∨
          featureAt vheWitnessT.regs .FEAT_LS64_ACCDATA = true at h
        rw [hv, ha] at h; simp at h
      noImpDefSys := by intro alt halt pa a g p hok; rw [Mapped.wordOf halt hok]; decide +kernel
      esbCfg := by
        intro alt halt pa a g p hok hesb; rw [Mapped.wordOf halt hok] at hesb; exact absurd hesb (by decide +kernel)
      noMteStoreOnly := vMteSO
      pmuUserOff := vPmu
      mte4PAuth2 := fun h => by
        change featureAt vheWitnessT.regs .FEAT_MTE4 = true at h; rw [vMte4] at h; cases h
      el3SysTrapRes0 :=
        ⟨fun _ => by
          change _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get vheWitnessT.regs) = 0#1
          exact (gb10CptrEl3EsmRes0_iff _).1 (gb10CptrEl3EsmRes0_T),
         fun _ _ => by
          change _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get vheWitnessT.regs) = 0#1
          exact (gb10ScrPienRes0_iff _).1 (gb10ScrPienRes0_T)⟩ }

/-- **Non-vacuity (decisions 278, 334)**: a full `S3Hyp` start state at which every `CfgScope` atom holds. -/
public theorem s3Hyp_cfgScope_sat :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc ∧ CfgScope s := by
  refine ⟨fullInventory, Mapped.st false, Mapped.wCfg false, Mapped.wAcc false,
    { toS3HypBase := mapped_baseT, hdataBacked := Mapped.dataBacked }, ?_⟩
  unfold CfgScope
  decide +kernel

end IsaWitness.Chip.GB10.W11TdccL2Sat
