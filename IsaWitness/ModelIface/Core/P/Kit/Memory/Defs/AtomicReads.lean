/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.P.Kit.FeatureGate
public import IsaWitness.ModelIface.Decode.Interface.LdstRouting.Defs

@[expose] public noncomputable section

/-!
# LOAD/STORE kit: shared read footprint (`ldstReads`) and `Prog.Reads` proofs

Provides `ldstReads : List Loc` (containing `btiReads`, all 31 GPRs, `SP_EL0`, `FeatureImpl`,
`PSTATE.EL`,
`TSTATE`, `SPESampleInFlight`, `SCR_EL3`, `SCR`, `HCR_EL2`, `SCTLR_EL1`, `SCTLR_EL2`, and the MPAM
control
registers) and `Prog.Reads ldstReads` lemmas for all Ordered, RCpc, LSE Atomic, and Exclusive
single-register
programs.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.MemStep
    IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift IsaWitness.Std.FeatureGate
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.AtomicReads


end IsaWitness.Std.LdstKit.AtomicReads

/-! ## Shared decode-binding helpers -/

namespace IsaWitness.Std.LdstKit.AtomicReads

end IsaWitness.Std.LdstKit.AtomicReads

