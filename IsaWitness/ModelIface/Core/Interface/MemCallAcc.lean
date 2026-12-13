module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.MemCallAcc ([F], D641)

`accInputs`, the access-descriptor inputs read from the state (current EL, security state, TME
flag),
under its v10 name (v10 `Cycle/Proof/S3CallsQLSFrames1`); the success-path frames of the six memory
calls over it are `ModelFacts.MemCallAcc.Facts`. Definitions only (C7).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option autoImplicit false

namespace IsaWitness.Std.Cycle.Proof.S3CallsQ

/-- The access-descriptor inputs read from the state: current EL, security state, TME flag. -/
noncomputable def accInputs (s : SequentialState Regs oracleChoiceSource) : BitVec 2 × SecurityState
                × Bool :=
  (s.regs.PSTATE.EL, Mem.security0 s.regs, Mem.tmeFlag s.regs)

end IsaWitness.Std.Cycle.Proof.S3CallsQ
