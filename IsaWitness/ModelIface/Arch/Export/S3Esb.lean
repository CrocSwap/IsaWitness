/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.S3Esb
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
import IsaWitness.ModelIface.Arch.Exception.Internal.S3EsbMain
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.HaltedOff
import IsaWitness.ModelIface.Arch.Fetch.FetchTransport

public section
/-! [X] (D899): exports `ModelIface.Arch.S3Esb.Facts`. -/
set_option autoImplicit false

namespace IsaWitness.Export.S3Esb

instance facts [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
    IsaWitness.ModelIface.Arch.S3Esb.Facts where
  esb_hint_run hUser hOff hRme hNmi hTme hA hV hInt :=
    IsaWitness.ModelIface.Arch.S3Esb.esb_hint_run
      ⟨hUser, IsaWitness.Std.UserView.S4Proofs.HaltedOff.haltedAt_of_off hOff, hRme⟩
      hNmi hTme hA hV hInt
  cfgAt_regs_only := IsaWitness.Std.Translate.Proof.cfgAt_regs_only

end IsaWitness.Export.S3Esb
