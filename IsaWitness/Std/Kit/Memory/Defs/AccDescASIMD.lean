/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.Std.Kit.Memory.Internal.MpamASIMD
public import IsaWitness.Std.Kit.Memory.Internal.MemStep

@[expose] public section

/-! SIMD&FP descriptor construction, with the kind, streaming bit, and retained fields from the frozen model. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem

def accASIMD (memop : MemOp) (nontemporal tagchecked : Bool) (seed : AccessDescriptor)
    (el : BitVec 2) (security : SecurityState) (mpam : MPAMinfo) (streaming transactional : Bool) :
    AccessDescriptor :=
  { accGPR memop nontemporal tagchecked seed el security mpam transactional with
    acctype := .AccessType_ASIMD
    streamingsve := streaming }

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
  pure (adjust (accASIMD memop nontemporal tagchecked seed pstate.EL security mpam streaming transactional))

def accASIMD0 (memop : MemOp) (nontemporal tagchecked : Bool)
    (seed : AccessDescriptor) (r : Regs) : AccessDescriptor :=
  accASIMD memop nontemporal tagchecked seed r.PSTATE.EL (security0 r)
    (mpamASIMD0 r) (streaming r) (tmeFlag r)

def accVectorSites (r : Regs) : List Nat := security0Sites r ++ mpamASIMD0Sites r

def accASIMDProg (memop : MemOp) (nontemporal tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  .choose 769 (.model .AccessDescriptor) fun seed =>
    .skip accVectorSites (.peek (accASIMD0 memop nontemporal tagchecked seed) k)

end IsaWitness.Std.Mem
