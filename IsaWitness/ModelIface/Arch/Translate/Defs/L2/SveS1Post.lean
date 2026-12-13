/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.S1Top
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.ClassAt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option autoImplicit false

omit hMF in
/-- The spec's result for `va`, in the form stage 1 of a data access realises: an allowed
alternative, its outcome on
the stage-1 result, the leaf update in memory, and the descriptor accesses in order. -/
def S1PostClass (s : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (c : Cfg) (f
    : FaultRecord)
    (t : State) (r : FaultRecord × AddressDescriptor) (u : State) : Prop :=
  let R := translate c (memOf s) (accessOf acc aligned) va
  ∃ alt ∈ R.alts, ∃ evs, S1Out s va acc c f alt.outcome r ∧ classAt alt.outcome r.2 ∧
    FrameUpd c.ee (leafBase acc R t) u evs alt.update ∧
    memAccesses evs = accessesOf R alt.update

end IsaWitness.Std.Translate.Proof
end
