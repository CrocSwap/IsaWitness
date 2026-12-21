/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.ExclusiveMonitor
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Mem
namespace IsaWitness.Std.Mem.ExclusiveMonitor
set_option autoImplicit false

/-- The flag is written before the model checks the load monitor address. -/
def StepInt.monitorSetState (s : State) : State :=
  {s with regs := Register.__ExclusiveMonitorSet.set true s.regs}

def StepInt.monitorAccess (op : MemOp) (s : State) : AccessDescriptor :=
  accExLDST0 op false false (adDraw s) s.regs


end IsaWitness.Std.Mem.ExclusiveMonitor
