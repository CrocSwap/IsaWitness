/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.CallSupervisor
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.SoftwareBreakpoint
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.SpAlignmentFault
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.BranchTargetException
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.UndefinedFault
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.SystemAccessTrap
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.FpAccessTrap
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.CheckSupervisorTrap
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.SpeBranch
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.BrbeBranch
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.SpeSampleExt
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.SpeSetDataVA
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.PmuEvent
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.AddPACIA
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.AddPACIB
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.AddPACDA
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.AddPACDB
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.AuthIA
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.AuthIB
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.AuthDA
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.AuthDB
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.AddPACGA
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.Strip
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

/-!
# Proved `CallFootprint`s for Exception, Profiling, Pointer-Auth, Event, and ModelDefect `CallKind`s

Unconditional whole-run (`ok` and `error` via `resultState`) register write-frames for:
- 9 exception-shaped kinds: `callSupervisor`, `softwareBreakpoint`, `spAlignmentFault`,
  `branchTargetException`, `undefinedFault`, `systemAccessTrap`, `fpAccessTrap`,
  `takeException`, `checkSupervisorTrap`
- `profile` (all 5 `ProfOp` constructors)
- `pac` (all 10 `PacOp` constructors)
- 3 pure kinds (`ws := []`): `barrier`, `barrierExt`, `defect .ldxpOverlap128`

Every architectural configuration/translation/ID/TLS/MPAM register remains outside `memCallWrites`.
-/
