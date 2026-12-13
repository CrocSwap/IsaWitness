module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Exception.Defs.Trace

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.EntrySegment` (charter H6:
  definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.EntrySegment`).
  -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The ordinary segment after SVE zeroing, as produced by either entry path. -/
abbrev EntrySeg2 (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s : State) (e : exception) (t : State) : Prop :=
  ∃ s2 u : State, s2.regs = s.regs ∧ MaybeZeroSVEUppers el s2 = .ok () u ∧
    seg2 el rec ret off false false u = .error (.User e) t

end IsaWitness.Std.Exception
