/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprintFrames.Shared
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintCore
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames
import IsaWitness.ModelIface.Arch.Memory.Internal.LS64Footprints.MemLoad64B
import IsaWitness.ModelIface.Arch.Memory.Internal.LS64Footprints.MemStore64B
import IsaWitness.ModelIface.Arch.Memory.Internal.LS64Footprints.MemStore64BRet

/-!
# Proved `CallFootprint`s for the FEAT_LS64 memory calls

Unconditional whole-run register write-frames (`ok` and `error` via `resultState`) for `load64B`,
`store64B`
and `store64BRet` (`MemLoad64B`, `MemStore64B`, `MemStore64BWithRet`), outside `memCallWrites`, as
in
`Memory/CallFootprints`.
-/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.CallFootprintCore IsaWitness.Std.Mem.CallFootprintFrames
set_option autoImplicit false

namespace IsaWitness.Std.Mem.LS64Footprints

omit hMF in
def load64BFootprint : CallFootprint .load64B where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | mem m =>
      cases m with
      | load64B va acc =>
        exact agree_of_outside (memLoad64B_outside va acc) s l hl
      | _ => cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def store64BFootprint : CallFootprint .store64B where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | mem m =>
      cases m with
      | store64B va v acc =>
        exact agree_of_outside (memStore64B_outside va v acc) s l hl
      | _ => cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def store64BRetFootprint : CallFootprint .store64BRet where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | mem m =>
      cases m with
      | store64BRet va v acc =>
        exact agree_of_outside (memStore64BRet_outside va v acc) s l hl
      | _ => cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk


end IsaWitness.Std.Mem.LS64Footprints
