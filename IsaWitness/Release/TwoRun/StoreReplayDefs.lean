/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePairDefs
public import IsaWitness.Release.TwoRun.SturExample
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate

open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset
namespace IsaWitness.Release.TwoRun.Store
namespace Replay
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
noncomputable section


/-- With X1 = 8 and a displacement of −8, STP WZR,W1 writes 0 then 8 at VA 0. -/
@[expose] def ex : Fields := ⟨0,126,1,1,31⟩
@[expose] def initial := offsetState ex (Single.source 0)
@[expose] def acc0 (D : AccessDescriptor) := descriptor (tc ex) D (seen form (Single.source 0))

end
end Replay
end IsaWitness.Release.TwoRun.Store
