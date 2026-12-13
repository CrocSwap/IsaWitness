module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Reads
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryValueFrames
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.PostValuesEarly` (charter H6:
  definition-only module; the proofs stay in
  `IsaWitness.Std.Arch.Exception.Internal.PostValuesEarly`). -/

@[expose] public noncomputable section

-- CORE: compose the exact PSTATE writes with their source NMI, SCTLR and PAN reads.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception
set_option autoImplicit false


/-- Bank selected by an exception-level SCTLR read. -/
def entrySctlr (el : BitVec 2) (r : Regs) : BitVec 64 :=
  if el = EL1 then Register.SCTLR_EL1.get r else
    if el = EL2 then Register.SCTLR_EL2.get r else Register.SCTLR_EL3.get r

open IsaWitness.Std.Mem

/-- The PSTATE writes after the banked save and before the optional UAO/BTI/SSBS/TCO writes. -/
def post5EarlyPstate (p : ProcState) (sctlr : Option (BitVec 64)) (pan : Bool) : ProcState :=
  let p := { p with SS := 0#1 }
  let p := sctlr.elim p (fun w => { p with ALLINT := ~~~(_get_SCTLRType_SPINTMASK w) })
  let p := { p with D := 1#1, A := 1#1, I := 1#1, F := 1#1, IL := 0#1 }
  if pan then { p with PAN := 1#1 } else p

end IsaWitness.Std.Exception
