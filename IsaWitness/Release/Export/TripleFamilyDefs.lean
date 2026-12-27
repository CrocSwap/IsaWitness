/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.TripleStartDefs

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Structure
namespace IsaWitness.Release.Export.Memory.Triple
set_option autoImplicit false

abbrev family (base : State) (a b : BitVec 64) (i : BitVec 64 × BitVec 64) :=
  tripleStartLo64 base a b i.1 i.2

end IsaWitness.Release.Export.Memory.Triple
