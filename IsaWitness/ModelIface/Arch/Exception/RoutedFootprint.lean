/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.RoutedFootprint.Defs
import IsaWitness.ModelIface.Arch.Exception.RoutedFootprint.Defs
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false

theorem routed_footprintRestore : RoutedFootprintRestore entrySub := by
  intro el rec ret off s ctx quiet e t taken
  obtain ⟨_, _, _, _, _, _, _, _, footprint, _, _⟩ :=
    ((takeException_observed el rec ret off s ctx quiet).2 e t taken).2
  exact footprint

end IsaWitness.Std.Exception.Iesb
end
