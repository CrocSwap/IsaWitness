/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.LaneRunDefs
public import IsaWitness.Std.Cycle.Proof.StructureTargets
public import IsaWitness.Std.Forms.SimdStructure.Decode

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Forms.SimdStructure
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
@[expose] public section

/-- Destination order, including repetitions, for a structure load word.
The caller establishes form membership. -/
def structureTargets (w : BitVec 32) : List (Fin 32) :=
  let rt := target (w.extractLsb' 0 5)
  if w.getLsbD 24 then
    laneTargets ((if w.getLsbD 13 then 3 else 1) + (if w.getLsbD 21 then 1 else 0)) rt
  else
    let sz := w.extractLsb' 10 2
    let q := w.extractLsb' 30 1
    match multipleFormat (w.extractLsb' 12 4) sz q with
    | none => []
    | some shape => multipleTargets (memorySize q sz) shape rt 0 shape.repeats

def StructureExit (ts : List (Fin 32)) (p : Prog) (x t : State) : Prop :=
  FormExitFP p x t ∨ ∃ u, p.run t = .error (.User (.Error_ExceptionTaken ())) u ∧
    LaneFault ts (projRegs t) u

def StructureOrder (ts : List (Fin 32)) (p : Prog) : Prop :=
  ∀ ⦃W : Footprint⦄ ⦃x : State⦄, GapCtx W x → WriteFpOK W → W.Pairwise Exception.Disj →
    ProgSetsSat (CensusSet W) p → ∀ G, p.CallArgs @ErrorCallQ G → ∀ t, G t.regs →
    ExecInvP W x t → StructureExit ts p x t

def StructureFaultForm {f : Form} (w : FormWitness f) : Prop :=
  ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x,
    StructureOrder (structureTargets (w.spec.encode x)) (cs.prog real x)

def CheckedStructure (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, fullInventory f = some w → StructureFaultForm w

end
end IsaWitness.Std.Cycle.Proof
