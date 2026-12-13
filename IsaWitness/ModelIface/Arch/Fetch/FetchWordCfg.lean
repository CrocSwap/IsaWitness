/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Fetch.V22
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr
public import IsaWitness.ModelIface.Arch.Translate.Internal.Wf

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! D850 split of v10 `Fetch.FetchWord` (verbatim): the walk configuration is constant on a VA
range. `Arch.Memory.Internal.StoreProof` cites it; the rest of `Fetch.FetchWord` needs the
Translate L2 cone (`WpDet`), so this theorem lands first and `Fetch.FetchWord` imports it. -/

open Sail ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

/-- The state selects the same walk configuration for all addresses in a VA range. -/
theorem cfgAt_sameVARange (s : State) (va vb : BitVec 64)
    (range : va.getLsbD 55 = vb.getLsbD 55) : cfgAt s va = cfgAt s vb := by
  -- v10 `Translate.Internal.WpDet.access55`, local here (WpDet is in the Translate L2 cone)
  have access55 (va : BitVec 64) : BitVec.access va 55 = BitVec.ofBool (va.getLsbD 55) := by
    unfold BitVec.access; congr 1
  have hv : AArch64_GetVARange va = AArch64_GetVARange vb := by
    unfold AArch64_GetVARange
    rw [access55, access55, range]
  have wp (r : Regime) : AArch64_GetS1TTWParams r .SS_NonSecure va =
      AArch64_GetS1TTWParams r .SS_NonSecure vb := by
    unfold AArch64_GetS1TTWParams
    rw [hv]
  have epd (r : Regime) : AArch64_S1EPD r va = AArch64_S1EPD r vb := by
    unfold AArch64_S1EPD
    rw [hv]
  have ttbr (r : Regime) : AArch64_S1TTBR r va = AArch64_S1TTBR r vb := by
    unfold AArch64_S1TTBR
    rw [hv]
  unfold cfgAt
  simp only [range, wp, epd, ttbr]

end IsaWitness.Std.UserView
