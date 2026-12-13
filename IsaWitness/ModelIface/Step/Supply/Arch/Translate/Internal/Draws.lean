module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

macro "quiet_tac" : tactic => `(tactic| repeat (first
 
  | exact Quiet.pure _
  | exact Quiet.bv _ _
  | exact Quiet.intAt _
  | exact Quiet.boolAt _
  | exact Quiet.pick _ _ _
  | exact Quiet.fullAddress _ | exact Quiet.chooseAt _ _ | refine Quiet.bind ?_ (fun _ => ?_)))
