/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.Receipt.Lo32Defs
public import IsaWitness.ModelIface.Arch.Interface.UserIrqEvents
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.AbortHandoff
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.L2.TopFrame
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.IntHookEl0
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.EntryInterruptRoutes
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.EntryCatchRuns
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Config
import IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32
import IsaWitness.ModelIface.Arch.Exception.Internal.S3InterruptMain
import IsaWitness.ModelIface.Arch.Exception.Internal.S3InterruptTransport

public section
/-! [X] (D971): exports ModelIface.Arch.UserIrqEvents.Facts. -/
set_option autoImplicit false

namespace IsaWitness.Export.UserIrqEvents

instance facts
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open] :
    IsaWitness.ModelIface.Arch.UserIrqEvents.Facts where
  takePending_events := IsaWitness.ModelIface.Arch.S3Interrupt.takePending_events

end IsaWitness.Export.UserIrqEvents
