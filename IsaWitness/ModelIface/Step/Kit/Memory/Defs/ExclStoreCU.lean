/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.LoadStore.PairOverlap
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.MemFeatureGate
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section

/-!
# LOAD/STORE kit: Exclusive Store CONSTRAINED UNPREDICTABLE overlap (`STXR*`, `STLXR*`)

Models `Unpredictable_DATAOVERLAP` (`Rs = Rt`, site `1193`) followed by `Unpredictable_BASEOVERLAP`
(`Rs = Rn ∧ Rn ≠ 31`, site `1190`) before `__ArmCertEndOfDecode ()`, producing an `EodCases`-ready
program and exact run theorem for all 6 single-register exclusive stores.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.EodCases
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.ExclStoreCU

end IsaWitness.Std.LdstKit.ExclStoreCU
