/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.Exit
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.User.Lanes
namespace IsaWitness.Release.Observed
set_option autoImplicit false
@[expose] public noncomputable section

/-- The caller supplies the *actual* entry bank. Equality with the nominal
Sail poststate is a theorem for that model only. -/
def bank (op : Form) (w : BitVec 32) (a b : UserRegs) : Prop :=
  b = a ∨ selected structureTargets op w a b

/-- The caller independently supplies the decoded form and its failing execution. -/
def shownCase (op : Form) (w : BitVec 32) (a : UserRegs) (u : State) (b : UserRegs) : Prop :=
  if ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24 ∨
      ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x34 then
    bank op w a b
  else b = projRegs u

def shownOther (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State)
    (b : UserRegs) : Prop :=
  b = projRegs s ∨ (fpTrapExit t ∧ ProjRegsFP (projRegs s) b) ∨
    (dataClass t ∧ ∃ f x dr w r u, ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s f x dr w ∧ ExecForm real inv w x r d cs ∧
      (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
      u.regs.PSTATE.EL ≠ 0#2 ∧ SyncEnd u t ∧ bank d.form w (projRegs s) b)

end
end IsaWitness.Release.Observed
