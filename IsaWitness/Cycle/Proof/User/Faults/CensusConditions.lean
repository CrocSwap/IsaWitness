/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Faults.ProfileCondition
public import IsaWitness.Cycle.Interface.UserRoutes

@[expose] public noncomputable section
open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- Call kinds excluded from standard census fault forms. -/
def censusExcludedCalls : List CallKind :=
  [CallKind.sys, .userSys, .sysInstr128, .timedWait, .callSupervisor, .checkSupervisorTrap]

/-- A form witness whose every case satisfies `ErrorOrder` and avoids excluded system calls. -/
def CensusFaultForm {f : Form} (w : FormWitness f) : Prop :=
  (∀ k ∈ w.effects.calls, k ∉ censusExcludedCalls) ∧
  CallKind.takeException ∉ w.effects.calls ∧
  ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, ErrorOrder (cs.prog real x)

/-- A form witness whose cases satisfy `ProfileOrder` (`ErrorQuiet`) and avoid system calls. -/
def ProfileFaultForm {f : Form} (w : FormWitness f) : Prop :=
  (∀ k ∈ w.effects.calls, k ∉ censusExcludedCalls) ∧
  CallKind.takeException ∉ w.effects.calls ∧
  ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, ProfileOrder (cs.prog real x)

/-- Inventory-parameterized list predicate for checked census fault forms. -/
def CheckedCensus (inv : InventoryWitnesses) (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, inv f = some w → CensusFaultForm w

/-- Inventory-parameterized list predicate for checked profile fault forms. -/
def CheckedProfile (inv : InventoryWitnesses) (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, inv f = some w → ProfileFaultForm w

end IsaWitness.Cycle.Proof.User.Faults
