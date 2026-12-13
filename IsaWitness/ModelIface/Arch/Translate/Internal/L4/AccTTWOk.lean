/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.AccTTW
public import IsaWitness.ModelIface.Arch.Exception.Feat

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-- `StAccTTW` under the d2.6.1 execution-state guard (`L4Hyp.exec`): ct-1's `accTTW_el0_frame`,
with the security
encoding valid because `cfgAt` found RME not implemented. -/
theorem accTTW_ok : StAccTTW := by
  intro s s0 va c wp0 w H tl vr acc
  obtain ⟨el, nrw, a64, a32⟩ := H.exec
  have hrme : featureAt s0.regs .FEAT_RME = false := by
    have h := H.facts.rme
    rw [← H.regs]
    unfold runVal HaveRME at h
    rw [Exception.isFeatureImplemented_run] at h
    simpa using h
  exact accTTW_el0_frame el nrw a64 a32 (fun h => absurd (hrme ▸ h) (by decide)) tl vr acc

end IsaWitness.Std.Translate.Proof
