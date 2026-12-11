module
public import IsaWitness.Std.Arch.Translate.Internal.L2.Alt
public import IsaWitness.Std.Arch.Translate.Internal.Loop.StageTail
public import IsaWitness.Std.Arch.Translate.Defs.L2.Tail
public import IsaWitness.Std.Arch.Translate.Internal.L4.Disch
public import IsaWitness.Std.Arch.Translate.Internal.WpDet
public import IsaWitness.Std.Arch.Translate.Internal.L4.AccTTE

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.L2.S1Top` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.L2.S1Top`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-- The state the steps after a leaf start from: for an instruction fetch, `InGuardedPage` holds the leaf's GP bit
(written by `AArch64_S1Translate` when the walk reaches the leaf). -/
def leafBase (acc : AccessDescriptor) (R : Result) (t : State) : State :=
  match R.leaf with
  | some (_, _, d, _) => regsAt acc d t
  | none => t

/-- The spec's result for `va`, in the form stage 1 of a data access realises: an allowed alternative, its outcome on
the stage-1 result, the leaf update in memory, and the descriptor accesses in order. -/
def S1Post (s : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (c : Cfg) (f : FaultRecord)
    (t : State) (r : FaultRecord × AddressDescriptor) (u : State) : Prop :=
  let R := translate c (memOf s) (accessOf acc aligned) va
  ∃ alt ∈ R.alts, ∃ evs, S1Out s va acc c f alt.outcome r ∧ FrameUpd c.ee (leafBase acc R t) u evs alt.update ∧
    memAccesses evs = accessesOf R alt.update

end IsaWitness.Std.Translate.Proof
