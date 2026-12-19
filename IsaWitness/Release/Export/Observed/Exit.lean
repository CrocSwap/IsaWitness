/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.Roles
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.Cycle.Interface.UserEntry
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.User.Lanes
namespace IsaWitness.Release.Observed
set_option autoImplicit false
@[expose] public noncomputable section

/-- A matched lower-EL synchronous data abort or watchpoint, on the
selected data operation. The syndrome alone cannot authorize a write. -/
def dataClass (u : State) : Prop :=
  let ec := ((Boundary.entryEsr u).toNat >>> 26) % 64
  ec = 0x24 ∨ ec = 0x34

def direct (op : Form) (w : BitVec 32) (a : UserRegs) (u : State) : Prop :=
  projRegs u = a ∨
    (dataClass u ∧ op ∉ formsStructureLoads ∧ selected structureTargets op w a (projRegs u))

/-- This is a projection on the complete decoded footprint and the terminal read.
    Ordered execution and its actual cut index are checked separately. -/
def fault (targets : List (Fin 32)) (a : UserRegs) (u : State) : Prop :=
    LaneAgree targets a (projRegs u) ∧ CycleEpilogueReady u ∧
    ∃ (r : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor),
      Mem_read va n acc r = .error (.User (.Error_ExceptionTaken ())) u ∧
      LaneAgree targets (projRegs r) (projRegs u)

def structured (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State) : Prop :=
  Boundary.cycleSvcWord s = none ∧ dataClass t ∧
  ∃ f x dr w r u, ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s f x dr w ∧ ExecForm real inv w x r d cs ∧ d.form ∈ formsStructureLoads ∧
    (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
    u.regs.PSTATE.EL ≠ 0#2 ∧ SyncEnd u t ∧ projRegs t = projRegs u ∧
    fault (structureTargets w) (projRegs s) u

def ordinary (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State) : Prop :=
  projRegs t = projRegs s ∨
    (Boundary.cycleSvcWord s = none ∧ dataClass t ∧
      ∃ f x dr w r u, ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
        ReachExec s f x dr w ∧ ExecForm real inv w x r d cs ∧
        (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
        u.regs.PSTATE.EL ≠ 0#2 ∧ SyncEnd u t ∧ projRegs t = projRegs u ∧
        d.form ∉ formsStructureLoads ∧ selected structureTargets d.form w (projRegs s) (projRegs t))

def other (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State) : Prop :=
  ordinary real inv s t ∨
    (fpTrapExit t ∧ ProjRegsFP (projRegs s) (projRegs t)) ∨ structured real inv s t

def entry (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State) : Prop :=
  (EntryOffsetFP s t ∨ (Boundary.cycleSvcWord s = none ∧ other real inv s t)) ∧ EntryHostPC s t

def caseExit (s : State) (w : BitVec 32) (op : Form) (p : Prog) (x r : State) : Prop :=
  ∀ u, (∀ e, p.run r = .error (.User e) u →
      (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW x u → projRegs u = projRegs r) ∧
    (p.run r = .error (.User (.Error_ExceptionTaken ())) u →
      u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧
      (direct op w (projRegs r) u ∨
       (Boundary.cycleSvcWord s ≠ none ∧ ((Boundary.entryEsr u).toNat >>> 26) % 64 = 21 ∧
        {projRegs u with pc := (projRegs u).pc - 4#64} = projRegs r) ∨
       (Boundary.cycleSvcWord s = none ∧ fpTrapExit u ∧ ProjRegsFP (projRegs r) (projRegs u)) ∨
       (Boundary.cycleSvcWord s = none ∧ op ∈ formsStructureLoads ∧ dataClass u ∧
        fault (structureTargets w) (projRegs r) u)))

end
end IsaWitness.Release.Observed
