/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Exception.Internal.Stmts` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
/-- The ESR exception class of a user-reachable cause taken from EL0 (lower level) to AArch64. -/
def ecLower : Exception → Option Nat
  | .Exception_Uncategorized => some 0x00
  | .Exception_AdvSIMDFPAccessTrap => some 0x07
  | .Exception_BranchTarget => some 0x0D
  | .Exception_IllegalState => some 0x0E
  | .Exception_SupervisorCall => some 0x15
  | .Exception_SystemRegisterTrap => some 0x18
  | .Exception_SVEAccessTrap => some 0x19
  | .Exception_InstructionAbort => some 0x20
  | .Exception_PCAlignment => some 0x22
  | .Exception_DataAbort => some 0x24
  | .Exception_SPAlignment => some 0x26
  | .Exception_FPTrappedException => some 0x2C
  | .Exception_SoftwareBreakpoint => some 0x3C
  | _ => none

end IsaWitness.Std.Exception
