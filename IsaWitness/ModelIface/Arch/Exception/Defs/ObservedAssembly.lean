module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.PcValue
public import IsaWitness.ModelIface.Arch.Exception.Internal.PstateValues
public import IsaWitness.ModelIface.Arch.Exception.Defs.SpsrValues
public import IsaWitness.ModelIface.Arch.Exception.Defs.EsrTrace
public import IsaWitness.ModelIface.Arch.Exception.Defs.Only
public import IsaWitness.ModelIface.Arch.Exception.Internal.MemTags

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.ObservedAssembly` (charter H6:
  definition-only module; the proofs stay in
  `IsaWitness.Std.Arch.Exception.Internal.ObservedAssembly`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The footprint clause of `TakeExceptionObserved`, along an observed entry. -/
def FootprintRestore (sub : SubFootprints) : Prop :=
  ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State),
    EntryCtx el s → CatchQuiet s → ∀ (e : exception) (t : State),
    AArch64_TakeException el rec ret off s = .error (.User e) t →
    (entryFootprint el (sub.sve ++ sub.brbe ++ sub.spe)).restore s.regs t.regs = s.regs

end IsaWitness.Std.Exception
