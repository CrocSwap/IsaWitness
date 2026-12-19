/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePairDefs
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate

open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset
namespace IsaWitness.Release.TwoRun.Store
namespace Example
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
noncomputable section

@[expose] def ex : Fields := ⟨0,0,2,1,1⟩
@[expose] def initial := offsetState ex st
@[expose] def acc0 (D : AccessDescriptor) := descriptor (tc ex) D (seen form st)

end
end Example
end IsaWitness.Release.TwoRun.Store
