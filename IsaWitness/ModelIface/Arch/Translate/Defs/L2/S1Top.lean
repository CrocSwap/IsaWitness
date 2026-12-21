/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.S1Out
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.S1Top
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Alt
import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.StageTail
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Tail
import IsaWitness.ModelIface.Arch.Translate.Internal.L4.Disch
import IsaWitness.ModelIface.Arch.Translate.Internal.WpDet
import IsaWitness.ModelIface.Arch.Translate.Internal.L4.AccTTE

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.L2.S1Top` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.L2.S1Top`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate


omit hMF in
/-- The spec's result for `va`, in the form stage 1 of a data access realises: an allowed
alternative, its outcome on
the stage-1 result, the leaf update in memory, and the descriptor accesses in order. -/
def S1Post (s : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (c : Cfg) (f :
    FaultRecord)
    (t : State) (r : FaultRecord × AddressDescriptor) (u : State) : Prop :=
  let R := translate c (memOf s) (accessOf acc aligned) va
  ∃ alt ∈ R.alts, ∃ evs, S1Out s va acc c f alt.outcome r ∧ FrameUpd c.ee (leafBase acc R t) u evs
      alt.update ∧
    memAccesses evs = accessesOf R alt.update

end IsaWitness.Std.Translate.Proof
