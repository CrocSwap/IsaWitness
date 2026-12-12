/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Inventory
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Card
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Consumer
public import IsaWitness.Std.Cycle.RegistryV2.Sve.BoundPolicy
public import IsaWitness.Std.Cycle.RegistryV2.Sve.CntbFacts
public import IsaWitness.Std.Cycle.RegistryV2.Sve.DupFacts
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PtrueFacts
public import IsaWitness.Std.Cycle.RegistryV2.Sve.WhileloFacts
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiFacts
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBrFacts
public import IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBiFacts
public import IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBrFacts

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

namespace Sve

/-- All eight certificates in a single fixed snapshot. -/
theorem inventory_facts :
    Census inventory (ClassFacts (localPolicy census draws encProgs)) :=
  install_census empty bundle cntbFacts dupFacts ptrueFacts whileloFacts
    ld1bBiFacts ld1bBrFacts st1bBiFacts st1bBrFacts

theorem inventory_census : Census inventory census :=
  inventory_census2 inventory_facts

theorem inventory_draws_safe : Census inventory draws :=
  inventory_draws inventory_facts

theorem inventory_encoding : Census inventory encProgs :=
  inventory_encProgs inventory_facts

/-- Closed over the eight-mask domain; no claim for an arbitrary outside word. -/
theorem release :
    Release (decoder Empty) reentry inventory (localPolicy census draws encProgs) :=
  card (p := bundle) inventory_facts

end Sve

end
end IsaWitness.Std.RegistryV2
