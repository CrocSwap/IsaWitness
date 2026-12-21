/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.ProjStep.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.AccessLog
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CallLogs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CutCoupled
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutDefs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutLift

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.OrderedCutLift
set_option autoImplicit false

theorem ordered :
    ∀ {H : IsaWitness.Std.UserView.Handler} {A : IsaWitness.Std.Leak.AccFnR}
      {W : IsaWitness.Std.Leak.WriteFnR} {p : IsaWitness.Std.Prog} {s f : IsaWitness.Std.State},
      IsaWitness.Std.Leak.CutCoupled (fun {α : Type} => H) (fun {α : Type} => A)
          (fun {α : Type} => W) p s f →
        IsaWitness.Std.Leak.OrderedCut s
          (IsaWitness.Std.UserView.Prog.runWith
            (fun {α : Type} (c : IsaWitness.Std.Call α) => c.run) p s)
          (IsaWitness.Std.Leak.accLogR (fun {α : Type} => H) (fun {α : Type} => A) p f)
          (IsaWitness.Std.Leak.writeLogR (fun {α : Type} => H) (fun {α : Type} => W) p f) :=
  @_root_.IsaWitness.Std.Leak.CutCoupled.ordered

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.OrderedCutLift
