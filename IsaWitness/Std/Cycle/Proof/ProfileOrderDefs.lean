/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.CensusFaultForm
open Sail ArmFull IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- The suffix after a projected write may contain a total profiling operation. -/
@[expose] def ProfileOrder (p : Prog) : Prop :=
  p.ErrorQuiet (Exception.Iesb.entryReadLocs ++ userLocs) @PartTakenTerm

@[expose] def ProfileFaultForm {f : Form} (w : FormWitness f) : Prop :=
  (∀ k ∈ w.effects.calls, k ∉ [CallKind.sys, .userSys, .sysInstr128,
    .timedWait, .callSupervisor, .checkSupervisorTrap]) ∧
  CallKind.takeException ∉ w.effects.calls ∧
  ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, ProfileOrder (cs.prog real x)

@[expose] def CheckedProfile (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, fullInventory f = some w → ProfileFaultForm w

end
end IsaWitness.Std.Cycle.Proof
