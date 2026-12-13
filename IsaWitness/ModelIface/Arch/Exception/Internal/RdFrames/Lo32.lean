/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldCongr.Lo32

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The lo32 query transfer, left out of the landed RdFrames with the lo32 pair pipeline. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
theorem lo32_queryD (el : BitVec 2) (a s : State) (hcfg : cfg a = cfg s) (v : Bool) (ta : State)
    (h : lowerUsing32 el a = .ok v ta) : QueryD (lowerUsing32 el) s v := by
  simp only [cfg, Prod.mk.injEq] at hcfg
  obtain ⟨hEL, hnRW, hF, h3, hS, hH, -, -, -, -, -⟩ := hcfg
  exact queryD_transfer _ (lo32_rmte el) a s v ta (lo32_congr el a s hnRW h3 hS hH hEL hF) h

end IsaWitness.Std.Exception
end
