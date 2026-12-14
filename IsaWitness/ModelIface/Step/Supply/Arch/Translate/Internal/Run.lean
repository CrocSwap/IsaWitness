module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-! Step mirror of `Arch.Translate.Internal.Run`'s `frame_tac` (verbatim), over the shimmed
    `FrameOk` facts. -/
macro "frame_tac" : tactic => `(tactic| repeat (first
  | exact FrameOk.occ _ | (refine FrameOk.ofQuiet ?_; quiet_tac; done) | refine FrameOk.map _ ?_
  | refine FrameOk.bind ?_ (fun _ => ?_)))

end IsaWitness.Std.Translate.Proof
