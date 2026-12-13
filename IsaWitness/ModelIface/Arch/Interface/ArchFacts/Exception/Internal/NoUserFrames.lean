/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Only
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesbControl
@[expose] public section
/-!
# IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.NoUserFrames

[F], D825: the tool-generated no-user and frame facts of the exception entry prefix that Step
uses (`source_no_user` / `source_projection_frame` in `Arch.Exception.Internal.{Catch, Only,
EntrySyncPlanFrames}`), stated verbatim; the instance is `Arch.Export.NoUserFrames`.
-/

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ArmFull.Functions
open IsaWitness.Std.Kit.Tools.NoUser IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Exception.Iesb (entrySyncPlan)
set_option autoImplicit false in
/-- Facts proved by the source tools in `Arch.Exception.Internal` (verbatim statements). -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.NoUserFrames.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  catchPre_noUser : NoUser catchPre
  entrySyncPlan_noUser : ∀ (el : BitVec 2), NoUser (entrySyncPlan el)
  entrySyncPlan_rmte : ∀ (el : BitVec 2), Preserves rmte (entrySyncPlan el)
  mz_noUser : ∀ (el : BitVec 2), NoUser (MaybeZeroSVEUppers el)
  mz_osec : ∀ (el : BitVec 2), Preserves osec (MaybeZeroSVEUppers el)
end IsaWitness.Std.Exception
