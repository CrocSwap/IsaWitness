module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved

/-! Definitions of `IsaWitness.Std.Arch.Exception.RoutedFootprint` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.RoutedFootprint`). -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false

/-- The footprint at an observed entry allows the target's IESB and DoubleFault features. -/
def RoutedFootprintRestore (sub : SubFootprints) : Prop :=
  ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State),
    EntryCtx el s → CatchQuiet s → ∀ (e : exception) (t : State),
    AArch64_TakeException el rec ret off s = .error (.User e) t →
    (entryFootprint el (sub.sve ++ sub.brbe ++ sub.spe)).restore s.regs t.regs = s.regs

end IsaWitness.Std.Exception.Iesb
end
