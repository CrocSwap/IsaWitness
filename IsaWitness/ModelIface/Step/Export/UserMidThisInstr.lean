/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.Pmu
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserMidThisInstr

public section
/-! [X] exports `userMid_thisInstr`: after `userMid enc opcode`, `__ThisInstr` = `opcode`. -/
set_option autoImplicit false

namespace IsaWitness.Export.UserMidThisInstr
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView

theorem userMid_thisInstr [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    (sF : State) (enc : __InstrEnc) (opcode : BitVec 32)
    (hCF : CycleExecReady sF) {sX : State} (h : userMid enc opcode sF = .ok () sX) :
    Register.__ThisInstr.get sX.regs = opcode :=
  IsaWitness.ModelIface.Step.S3ExecChain.ThisInstr.userMid_thisInstr sF enc opcode hCF h

end IsaWitness.Export.UserMidThisInstr
