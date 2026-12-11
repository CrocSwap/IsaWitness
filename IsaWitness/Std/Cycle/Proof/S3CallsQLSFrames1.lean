module
public import ArmFull
public import Std.Data.ExtHashMap.Basic
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
public import IsaWitness.Std.Kit.Memory.Defs.Security
public import IsaWitness.Std.Kit.Memory.Defs.AccDescEL0
import all Std.Data.ExtDHashMap.Basic
import all ArmFull
import all Std.Data.ExtHashMap.Basic
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! Decision 181: `accInputs` and the success-path frames of `Mem_read`, `Mem_read__1`, `Mem_set` (see `S3CallsQLSKit`). -/

public section
namespace IsaWitness.Std.Cycle.Proof.S3CallsQ

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Kit.Core
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

/-- The access-descriptor inputs read from the state: current EL, security state, TME flag. -/
@[expose] def accInputs (s : SequentialState Regs oracleChoiceSource) : BitVec 2 × SecurityState × Bool :=
  (s.regs.PSTATE.EL, Mem.security0 s.regs, Mem.tmeFlag s.regs)

source_success_projection_frame memRead_ok_accInputs :
  (fun (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) => Mem_read va size acc) using accInputs

source_success_projection_frame memReadP_ok_accInputs :
  (fun (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (p : Bool) => Mem_read__1 va size acc p) using accInputs

source_success_projection_frame memSet_ok_accInputs :
  (fun (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (v : BitVec (size * 8)) => Mem_set va size acc v) using accInputs

end IsaWitness.Std.Cycle.Proof.S3CallsQ
end
