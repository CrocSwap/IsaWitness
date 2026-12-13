/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Exc
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Bridge

public section

/-! [X] (D836, Release input) The signed S4 statement (D808 + H5), proved by
`Arch.Fetch.Internal.S4Bridge.s4_fetchInstr_holds` over the fact classes of the S4 chain (the Arch
layer below; Release keeps the non-closed ones as named hypotheses). `S4Frames`, `S4ExcFrames` and
`S4Mapped.Facts` are declared in the chain modules imported publicly here so Release can name them
(C8). Imported only by Release. -/
set_option autoImplicit false

namespace IsaWitness.Export.S4
open IsaWitness.ModelIface.Arch.ArchFacts
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [Exception.Internal.AbortHandoff.Facts.Part0] [Exception.Internal.AbortHandoff.Facts.Part1]
  [Exception.EntryAbortRoute.Facts] [Exception.Internal.EntryLiveness.Facts]
  [Exception.Internal.EntryReportRuns.Facts] [Exception.Internal.AbortTarget.Facts]
  [Translate.Internal.L2.TopAddr.Facts] [Exception.Internal.EntryIesbObserved.Facts]
  [Fetch.FetchControl.Facts] [Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts]
  [Fetch.FetchTransport.Facts] [Exception.Internal.TranslateFault.Facts]
  [Exception.Internal.EntrySecurityState.Facts] [Exception.Internal.S6Frames.Facts]

theorem s4_fetchInstr [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped.Facts] :
    IsaWitness.Std.Cycle.s4_fetchInstr_stmt :=
  IsaWitness.Std.Cycle.Proof.s4_fetchInstr_holds

end IsaWitness.Export.S4
