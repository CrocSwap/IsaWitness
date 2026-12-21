/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprints
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreAccV2
public import IsaWitness.ModelIface.Arch.Memory.Defs.UserSysFootprint
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Arch.Memory.Internal.UserSysFootprint.MsrImm

/-! Register footprints for memory calls and immediate system register writes. -/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core IsaWitness.Std.Mem.UserSysFootprint
namespace IsaWitness.ModelIface.Arch.Export.MemoryFootprints

theorem msrImm_outside [IsaWitness.ModelIface.ModelFacts.ForArch]
    (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (field : PSTATEField) (operand : BitVec 4) :
    ObservationFrame.Preserves userSysOutside (UserSysOp.msrImm op1 crm op2 field operand).run :=
  IsaWitness.Std.Mem.UserSysFootprint.msrImm_outside op1 crm op2 field operand

end IsaWitness.ModelIface.Arch.Export.MemoryFootprints
