/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.FetchOracle

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.FetchOracle
set_option autoImplicit false

theorem counterexample :
    Exists.{1} fun (s : IsaWitness.Std.State) =>
      Exists.{1} fun (t : IsaWitness.Std.State) =>
        And (Eq.{1} t.regs s.regs)
          (And (Eq.{1} t.mem s.mem)
            (And (Eq.{1} t.choiceOcc s.choiceOcc)
              (And (Ne.{1} t.choiceState s.choiceState)
                (And
                  (Ne.{1} (IsaWitness.Std.UserView.ifetchAcc t)
                    (IsaWitness.Std.UserView.ifetchAcc s))
                  (Eq.{1}
                    (Option.map.{0, 0}
                      (fun (a : ArmFull.AccessDescriptor) =>
                        IsaWitness.Std.Translate.accessOf a Bool.true)
                      (IsaWitness.Std.UserView.ifetchAcc t))
                    (Option.map.{0, 0}
                      (fun (a : ArmFull.AccessDescriptor) =>
                        IsaWitness.Std.Translate.accessOf a Bool.true)
                      (IsaWitness.Std.UserView.ifetchAcc s))))))) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.counterexample

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.FetchOracle
