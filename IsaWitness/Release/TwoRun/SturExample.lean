/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SturDefs
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate

open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Forms.Impl.Forms.LoadStore.Stur
namespace IsaWitness.Release.TwoRun.Store
namespace Single
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
noncomputable section


/-- STUR X1, [X1, #-8] reads the old base as its payload. -/
@[expose] def ex : Fields := ⟨1,504,1,1⟩

@[expose] def source (va : BitVec 64) : State :=
  { st with regs := { st.regs with gpr := st.regs.gpr.setIfInBounds 1 (va + 8) } }

@[expose] def initial (va : BitVec 64) := sturState ex (source va)

@[expose] def acc0 (va : BitVec 64) (D : AccessDescriptor) :=
  descriptor (tc ex) D (seen form (source va))

end
end Single
end IsaWitness.Release.TwoRun.Store
