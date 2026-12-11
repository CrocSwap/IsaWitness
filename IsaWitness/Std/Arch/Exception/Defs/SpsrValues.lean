module
public import IsaWitness.Std.Arch.Exception.Defs.EntrySegment
public import IsaWitness.Std.Arch.Exception.Internal.FieldRun
public import IsaWitness.Std.Arch.Exception.Feat
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
public import IsaWitness.Std.Kit.Tools.ReadCongr

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.SpsrValues` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.SpsrValues`). -/

@[expose] public section

-- CORE: the frozen SPSR choice and observed banked save preserve the exact bit pattern.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception
set_option autoImplicit false

/-- The exact draw that can zero the saved BTYPE. The first, discarded draw precedes
the constrained choice. The remaining paths preserve BTYPE without a constrained draw. -/
def SavedBtypeDraw (rec : ExceptionRecord) (bti : Bool) (mid : State) (zero : Bool) : Prop :=
  if bti && !btypePreservedList rec.exceptype then
    ∃ (ignored : Bool) (afterFixed afterDraw : State),
      (do let l ← occLabel 720
          undefined_bool_at l ()) mid = .ok ignored afterFixed ∧
      ConstrainUnpredictableBool .Unpredictable_ZEROBTYPE afterFixed = .ok zero afterDraw
  else zero = false

end IsaWitness.Std.Exception
