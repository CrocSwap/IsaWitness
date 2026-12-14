/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.SeeRetry
public import IsaWitness.Cycle.Proof.S3V2.PartMid

public noncomputable section

/-!
# S3 V2 `FetchRetryTarget` (D1009)

Discharges `SeeRetry.FetchRetryTarget canon` directly from `PartMid.fetchInstr_ok_facts_v2`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.SeeRetry
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.SeeRetryTarget

theorem fetchRetryTarget_proved (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    (hCL : ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    FetchRetryTarget canon where
  retryTarget := fun {_ s c _} H hWR {_ _ _ _ d0} hReach hcl g hg => by
    obtain ⟨s4, hRF, hF, -⟩ := hReach
    obtain ⟨-, -, -, -, -, -, -, alt, halt, pa, a, nG, gp, hout, -, hword⟩ :=
      IsaWitness.Std.Cycle.Proof.S3V2.fetchInstr_ok_facts_v2 hCL hSA hS4 H hRF hF
    have hcf : classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) =
        some d0.form := by
      rw [← hword]
      unfold classify at hcl
      split at hcl
      · cases hcl
      · rename_i f hf
        split at hcl
        · cases hcl
        · split at hcl
          · cases hcl; exact hf
          · cases hcl
    exact hWR alt halt pa a nG gp hout d0.form g hcf (by rw [← hword]; exact hg)

end IsaWitness.Cycle.Proof.S3V2.SeeRetryTarget
