/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10
public import IsaWitness.ModelIface.Step.Export.UserCoreFpSupport
public import IsaWitness.ModelIface.Decode.Export.UserFpSignal
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Decode.FormsStep.FpException
namespace IsaWitness.Release.Export.CoreFpSupport
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- GB10 has no traps for floating-point exceptions: with the FPCR value that a program reads, an exception sets its
flag in FPSR, changes no other register, and the program goes on. -/
theorem noTrap (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (except : FPExc) :
    ∃ v t, FPCR_read () s = .ok v s ∧ FPProcessException except v s = .ok () t ∧
      t.regs = setCumulative except s.regs :=
  IsaWitness.ModelIface.Decode.CoreFpSupport.onlyFlag s cfg except

end IsaWitness.Release.Export.CoreFpSupport
