/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.FetchOracle
public import IsaWitness.ModelIface.Step.Export.UserFetchOracle
public import IsaWitness.Release.Export.WordDescFrame

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate

namespace IsaWitness.Release.Export.Memory.Translation
set_option autoImplicit false

/-- Registers fix the translation access in scope. Sharing the oracle and the
occurrence index at site 769 fixes the entire descriptor. -/
theorem fetch_oracle_frame {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (sc : InScope s va acc c) (regs : t.regs = s.regs) :
    (ifetchAcc t).map (fun a => accessOf a true) =
      (ifetchAcc s).map (fun a => accessOf a true) ∧
    (t.choiceState = s.choiceState → t.choiceOcc.getD 769 0 = s.choiceOcc.getD 769 0 →
      ifetchAcc t = ifetchAcc s) :=
  fetch_regs sc regs

end IsaWitness.Release.Export.Memory.Translation
