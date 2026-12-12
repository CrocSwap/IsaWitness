/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureOrderDefs
public import IsaWitness.Std.Cycle.Proof.LaneRunECDefs
public import IsaWitness.Std.Cycle.Proof.StructureTargets
public import IsaWitness.Std.Forms.SimdStructure.Decode

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Forms.SimdStructure
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
@[expose] public section

def StructureExitEC (ts : List (Fin 32)) (p : Prog) (x t : State) : Prop :=
  FormExitFP p x t ∨ ∃ u, p.run t = .error (.User (.Error_ExceptionTaken ())) u ∧
    LaneFault ts (projRegs t) u ∧ ((Release.Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24

def StructureOrderEC (ts : List (Fin 32)) (p : Prog) : Prop :=
  ∀ ⦃W : Footprint⦄ ⦃x : State⦄, GapCtx W x → WriteFpOK W → W.Pairwise Exception.Disj →
    ProgSetsSat (CensusSet W) p → ∀ G, p.CallArgs @ErrorCallQ G → ∀ t, G t.regs →
    ExecInvP W x t → StructureExitEC ts p x t

def StructureFaultFormEC {f : Form} (w : FormWitness f) : Prop :=
  ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x,
    StructureOrderEC (structureTargets (w.spec.encode x)) (cs.prog real x)

def CheckedStructureEC (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, fullInventory f = some w → StructureFaultFormEC w

end
end IsaWitness.Std.Cycle.Proof
