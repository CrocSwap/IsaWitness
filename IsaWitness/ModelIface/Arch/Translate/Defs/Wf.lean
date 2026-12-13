module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.View

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.Wf` (charter H6: definition-only module;
  the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.Wf`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate


end IsaWitness.Std.Translate.Proof
