/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Exception.S6FramesDefs
public import IsaWitness.Cycle.Interface.S6
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySecurityState
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePre
import IsaWitness.ModelIface.Arch.Exception.Internal.S6Frames
import IsaWitness.ModelIface.Arch.Exception.Internal.S6Exception
import IsaWitness.ModelIface.Arch.Debug.Internal.Off.SpePostOfPre
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySaveFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryBrbeFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryBranchReads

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

/-- D847: `S6Frames.Facts` from the landed Arch entry modules (EntryIesbSuffix, EntryCuts,
EntrySaveFrame, EntryPostFrame, EntryBrbeFrame, EntryBranchReads). -/
instance s6FramesFacts :
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts where
  takeException_segment := @IsaWitness.Std.Exception.Iesb.takeException_segment _
  takeException_cuts_of_segment := @IsaWitness.Std.Exception.takeException_cuts_of_segment _
  head5_save := @IsaWitness.Std.Exception.head5_save _
  post5_post := @IsaWitness.Std.Exception.Iesb.post5_post _
  brbeEntry_frame := @IsaWitness.Std.Exception.Iesb.brbeEntry_frame _
  vbar_regs := @IsaWitness.Std.Exception.Iesb.vbar_regs _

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
