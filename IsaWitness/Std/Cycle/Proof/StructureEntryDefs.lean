/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.StructureOtherExitEC
public import IsaWitness.Std.Release.Boundary.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- The non-system exception that permits a partial vector update.
Keep the actual decoded case, failing read and endpoint of the same instruction. -/
@[expose] def StructureEntry (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State) : Prop :=
  Boundary.cycleSvcWord s = none ∧ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
  ∃ f x dr w r u, ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s f x dr w ∧ ExecForm real inv w x r d cs ∧ d.form ∈ formsStructureLoads ∧
    (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
    u.regs.PSTATE.EL ≠ 0#2 ∧ SyncEnd u t ∧ projRegs t = projRegs u ∧
    LaneFault (structureTargets w) (projRegs s) u

end
end IsaWitness.Std.Cycle.Proof
