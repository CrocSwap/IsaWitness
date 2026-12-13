/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.PairFrames

@[expose] public noncomputable section

/-! EL0 preservation used by SIMD/FP stores and their writeback. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

theorem store_ok_el0 (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (v : BitVec (size * 8))
    (s t : State) (done : Mem_set va size acc v s = .ok () t) (el0 : s.regs.PSTATE.EL = 0#2) :
    t.regs.PSTATE.EL = 0#2 :=
  memSet_ok_el0 va size acc v s t done el0


end IsaWitness.Std.LdstKit
