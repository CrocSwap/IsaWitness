/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.NoUserFrames
import IsaWitness.ModelIface.Arch.Exception.Internal.Catch
import IsaWitness.ModelIface.Arch.Exception.Internal.Only
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySyncPlanFrames
public section
/-!
# IsaWitness.ModelIface.Arch.Export.NoUserFrames

[X], D825: the instance of `ArchFacts.Exception.Internal.NoUserFrames.Facts` from the
tool-generated proofs (to fold into the generated `Arch.Export.ArchFacts`).
-/

namespace IsaWitness.Export.NoUserFrames

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.NoUserFrames.Facts where
  catchPre_noUser := IsaWitness.Std.Exception.catchPre_noUser
  entrySyncPlan_noUser := IsaWitness.Std.Exception.Iesb.entrySyncPlan_noUser
  entrySyncPlan_rmte := @IsaWitness.Std.Exception.Iesb.entrySyncPlan_rmte hMF
  mz_noUser := IsaWitness.Std.Exception.mz_noUser
  mz_osec := @IsaWitness.Std.Exception.mz_osec hMF

end IsaWitness.Export.NoUserFrames
