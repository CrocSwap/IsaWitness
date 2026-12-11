module
public import IsaWitness.Std.Arch.Exception.Internal.MzSplit
public import IsaWitness.Std.Arch.Exception.Defs.Head5
public import IsaWitness.Std.Arch.Exception.Internal.LoopInv
public import IsaWitness.Std.Arch.Exception.Internal.FieldRun
public import IsaWitness.Std.Kit.SimdReg
public import IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.MzKeep` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.MzKeep`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def zlow (s : State) : Fin 32 → BitVec 128 := fun i => (s.regs._Z[i]).extractLsb' 0 128

end IsaWitness.Std.Exception
