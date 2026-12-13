/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AtomicReads
public import IsaWitness.ModelIface.Core.P.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public section

/-!
# LOAD/STORE kit: `BigEndian` at EL0

Evaluates `BigEndian acctype` at EL0 (`NormalEL0` / `MemReady`) when `acctype ≠ AccessType_NV2`:
bumps site `739`, skips `regime0Sites r ++ [667]` via `SCTLR_read__1 ()`, and reads
`_get_SCTLRType_E0E (sctlr0 r) != 0#1`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.MemStep
    IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.BigEnd
noncomputable section





/-- The register file of a state (the projection `BigEndian` keeps). -/
def bigEndRegs (s : State) : Regs := s.regs

end
end IsaWitness.Std.LdstKit.BigEnd
