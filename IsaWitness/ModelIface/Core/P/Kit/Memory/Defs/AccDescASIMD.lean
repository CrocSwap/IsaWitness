/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescASIMD
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.MpamASIMD
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.MemStep

@[expose] public noncomputable section

/-! SIMD&FP descriptor construction, with the kind, streaming bit, and retained fields from the
  frozen model. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem


noncomputable def asimdDescriptorModel (memop : MemOp) (nontemporal tagchecked : Bool)
    (adjust : AccessDescriptor → AccessDescriptor) : SailM AccessDescriptor := do
  let seed ← (Undef.model .AccessDescriptor).run (← occLabel 769)
  let pstate ← readReg Register.PSTATE
  let current ← readReg Register.PSTATE
  let security ← SecurityStateAtEL current.EL
  let mpam ← GenMPAMcurEL .AccessType_ASIMD
  let streaming ← InStreamingMode ()
  let transactional ← (do
    if (← HaveTME ()) then
      let tstate ← readReg Register.TSTATE
      pure (tstate.depth >b 0)
    else pure false : SailM Bool)
  pure (adjust (accASIMD memop nontemporal tagchecked seed pstate.EL security mpam streaming
      transactional))




end IsaWitness.Std.Mem
