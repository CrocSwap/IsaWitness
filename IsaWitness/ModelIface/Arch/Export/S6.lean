/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S6
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySecurityState
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePre
public import IsaWitness.ModelIface.Arch.Exception.Internal.S6Frames
import IsaWitness.ModelIface.Arch.Exception.Internal.S6Exception
import IsaWitness.ModelIface.Arch.Debug.Internal.Off.SpePostOfPre

public section

/-! [X] (D774/D782, Release input)
* `s6_exceptionEntry`: the signed S6 statement, proved by `Arch.Exception.Internal.S6Exception`
  over its fact classes (EntryIesbObserved, EntrySecurityState, S6Frames: the Arch layer below;
  Release keeps them as named hypotheses). `S6Frames.Facts` is declared in the class-only module
  `Arch.Exception.Internal.S6Frames`, imported publicly here so Release can name it (C8).
* `spePostFacts`: `SpePost.Facts` from `SpePre.Facts` (`Arch.Debug.Internal.Off.SpePostOfPre`).
Imported only by Release (C8). -/
set_option autoImplicit false

namespace IsaWitness.Export.S6
variable [IsaWitness.ModelIface.ModelFacts.ForArch]

theorem s6_exceptionEntry [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts] :
    IsaWitness.Std.Cycle.s6_exceptionEntry_stmt :=
  IsaWitness.Std.Cycle.Proof.s6_exceptionEntry_holds

theorem spePostFacts [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts] :
    IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts :=
  inferInstance

end IsaWitness.Export.S6
