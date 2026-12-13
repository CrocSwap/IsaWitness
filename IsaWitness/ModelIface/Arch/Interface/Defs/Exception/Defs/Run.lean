/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Exception.Defs.Run` that ArchFacts
statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
/-- The levels the model implements. -/
def haveELB (r : Regs) (el : BitVec 2) : Bool :=
  if el == 0#2 || el == 1#2 then true
  else if el == 2#2 then featureAt r .FEAT_AA64EL2 || featureAt r .FEAT_AA32EL2
  else featureAt r .FEAT_AA64EL3 || featureAt r .FEAT_AA32EL3

/-- The external view of EDSCR (bits 30:29 from MDCCSR_EL0). -/
def edscrB (r : Regs) : BitVec 32 :=
  Sail.BitVec.updateSubrange (Register._EDSCR.get r) 30 29 (BitVec.slice (Register.MDCCSR_EL0.get r)
      29 2)

/-- Debug state: EDSCR.STATUS is neither 0b000001 nor 0b000010. -/
def haltedB (r : Regs) : Bool :=
  !(_get_EDSCR_Type_STATUS (edscrB r) == 0b000001#6 || _get_EDSCR_Type_STATUS (edscrB r) ==
      0b000010#6)

end IsaWitness.Std.Exception
