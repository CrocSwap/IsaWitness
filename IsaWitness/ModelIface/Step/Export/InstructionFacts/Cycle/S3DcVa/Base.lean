/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DcVa.Base
set_option autoImplicit false

theorem sI_same :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {W : IsaWitness.Std.Footprint}
      {sX : IsaWitness.Std.State} (s u : IsaWitness.Std.State),
      Eq.{1} u.regs s.regs →
        Eq.{1} u.mem s.mem →
          Eq.{1} u.tags s.tags →
            IsaWitness.Std.Cycle.Proof.ExecInvW W sX s → IsaWitness.Std.Cycle.Proof.ExecInvW W sX u :=
  @_root_.IsaWitness.ModelIface.Step.S3DcVa.sI_same

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DcVa.Base
