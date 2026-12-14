/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail ArmFull ArmFull.Functions IsaWitness.Std

namespace IsaWitness.ModelIface.Step.S3ExecChain
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def readinessDebug (s : State) : BitVec 32 × BitVec 64 × BitVec 64 :=
  (Register._EDSCR.get s.regs, Register.BRBFCR_EL1.get s.regs, Register.BRBTS_EL1.get s.regs)

source_projection_frame spePre_readinessDebug_ec :
  fun (_ : Unit) => SPEPreExecution () using readinessDebug

end IsaWitness.ModelIface.Step.S3ExecChain
end
