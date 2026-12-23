/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.WalkPnch

public section
/-! [X] The PnCH walk parameter is 0 on a core without FEAT_THE. -/
set_option autoImplicit false

namespace IsaWitness.Export.WalkPnch
open ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

/-- Without FEAT_THE the `pnch` conjunct that `cfgAt` checks holds, in both supported regimes, for
every address and whatever `TCR2_ELx` holds. -/
theorem walkPnch_zero [IsaWitness.ModelIface.ModelFacts.ForArch]
    {s : State} {r : Regime} {va : BitVec 64} {w : S1TTWParams}
    (hr : isV1Regime r = true) (the : featureAt s.regs .FEAT_THE = false)
    (h : runVal (AArch64_GetS1TTWParams r .SS_NonSecure va) s = some w) : w.pnch = 0#1 :=
  ArchFacts.walkPnch_zero hr the h

end IsaWitness.Export.WalkPnch
