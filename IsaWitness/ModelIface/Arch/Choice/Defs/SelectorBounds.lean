module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Census.C27bSelect
public import IsaWitness.ModelIface.Arch.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldRun

/-! Definitions of `IsaWitness.Std.Arch.Choice.Internal.SelectorBounds` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Choice.Internal.SelectorBounds`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.Census
set_option autoImplicit false

def setAllowed (allow : Int → SailM Bool) (i : Int) (mask : BitVec 256) :
    SailM (ForInStep (BitVec 256)) := do
  let ok ← allow i
  pure (.yield (if ok then BitVec.update mask (Sail.Int.toNatChecked i) 1#1 else mask))

def mairAllows (isA64 : Bool) (i : Int) : SailM Bool := do
  let reserved ← S1ConstrainUnpredictableRESMAIR (integer_subrange i 7 0) isA64
  pure !reserved

def bpAllows (isA64 context : Bool) (i : Int) : SailM Bool :=
  let raw : BitVec 5 := integer_subrange i 4 0
  if isA64 then do
    let reserved ← C27bReservedBP64 (BitVec.setWidth 1 (BitVec.join1 [BitVec.access raw 4]))
      (Sail.BitVec.extractLsb raw 3 0) context
    pure !reserved
  else if i < 16 then do
    let reserved ← C27bReservedBP32 (Sail.BitVec.extractLsb raw 3 0) context
    pure !reserved
  else pure false

def controlAllows (isBreakpoint : Bool) (i : Int) : SailM Bool := do
  let raw : BitVec 6 := integer_subrange i 5 0
  let res ← C27bReservedControl (Sail.BitVec.extractLsb raw 4 3)
    (BitVec.setWidth 1 (BitVec.join1 [BitVec.access raw 2]))
    (BitVec.setWidth 1 (BitVec.join1 [BitVec.access raw 5]))
    (Sail.BitVec.extractLsb raw 1 0) isBreakpoint
  pure !res

def simpleAllows (which : Unpredictable) (width : Nat) (i : Int) : SailM Bool :=
  if i < 2 ^ width then C27bSimpleAllowed which i else pure false

def simpleBounded (which : Unpredictable) : Bool :=
  (which == .Unpredictable_EL2TIMESTAMP) ||
  (which == .Unpredictable_EL1TIMESTAMP) ||
  (which == .Unpredictable_RESERVEDNSxB) ||
  (which == .Unpredictable_RESTCF) ||
  (which == .Unpredictable_PMSCR_PCT) ||
  (which == .Unpredictable_RESDACR) ||
  (which == .Unpredictable_RESTEXCB) ||
  (which == .Unpredictable_RESPRRR)

end IsaWitness.Std.Census
end
