/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprintFrames.Shared
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Abort
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Translate
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.ExclusivePass
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.SetExclusive
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.MemReadP
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.MemSet2
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.MemAtomic
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.AlignmentFault

/-!
# Proved `CallFootprint`s for Memory, Atomic, and Exclusive `CallKind`s

Unconditional whole-run (`ok` and `error` via `resultState`) register write-frames for:
`read`, `readP`, `write`, `writeP`, `writePO`, `atomic`, `setExclusive`, `exclusivePass`.
Every architectural configuration/translation/ID/TLS register (`FeatureImpl`, `SCTLR_EL*`,
`HCR_EL2`,
`TCR_EL*`, `TTBR*`, `MAIR_EL*`, `VBAR_EL*`, `TPIDR*_EL0`, `MPAM*`, `ID_AA64*`, ...) is outside
`memCallWrites`.
-/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.CallFootprintCore
set_option autoImplicit false

namespace IsaWitness.Std.Mem.CallFootprintFrames

theorem alignmentAbort_outside (va : BitVec 64) (acc : AccessDescriptor) :
    Kit.Core.ObservationFrame.Preserves memOutside
      (do let f ← AlignmentFault acc; AArch64_Abort va f) :=
  Kit.Core.ObservationFrame.bind_preserves memOutside (AlignmentFault acc) (fun f =>
      AArch64_Abort va f)
    (alignmentFault_outside acc) (fun f => abort_outside va f)


end IsaWitness.Std.Mem.CallFootprintFrames
