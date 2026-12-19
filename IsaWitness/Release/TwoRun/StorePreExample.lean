/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePreDefs
public import IsaWitness.Release.TwoRun.SturExample
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate

open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Forms.Impl.Forms.LoadStore.StpPre
namespace IsaWitness.Release.TwoRun.Store
namespace Pre
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
noncomputable section


/-- A signed displacement changes X1 from 8 to 0. Both data registers are disjoint. -/
@[expose] def ex : Fields := ⟨0,126,3,1,2⟩
@[expose] def initial := preState ex (Single.source 0)
@[expose] def acc0 (D : AccessDescriptor) := descriptor (tc ex) D (seen form (Single.source 0))

end
end Pre
end IsaWitness.Release.TwoRun.Store
