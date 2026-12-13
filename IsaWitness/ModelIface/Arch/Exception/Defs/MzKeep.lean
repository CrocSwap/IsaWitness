module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.MzSplit
public import IsaWitness.ModelIface.Arch.Exception.Defs.Head5
public import IsaWitness.ModelIface.Arch.Exception.Internal.LoopInv
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldRun
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.MzKeep` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.MzKeep`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def zlow (s : State) : Fin 32 → BitVec 128 := fun i => (s.regs._Z[i]).extractLsb' 0 128

end IsaWitness.Std.Exception
