/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Base.Readiness

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
/-!
# Shared PMU query prefix in the MSR wrapper

The model evaluates this query even when the selected register is outside the PMU bank.
The counter count comes from IMPDEF; the accessible count is bounded even on the constrained draw branch.
-/
-- CORE: preserve the exact occurrence state while proving the range guarantee of the finite oracle draw.
namespace IsaWitness.Std.SysTable
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

def pmuNum (r : Regs) : Int := Register.NUM_PMU_COUNTERS.get r
def pmuHpmn (r : Regs) : Int := (_get_MDCR_EL2_Type_HPMN (Register.MDCR_EL2.get r)).toNat
def pmuConstrained (r : Regs) : Bool :=
  el2At r && ((pmuHpmn r >b pmuNum r) ||
    (!featureAt r .FEAT_HPMN0 && pmuHpmn r == 0))
def pmuAccessibleSites (r : Regs) : List Nat :=
  [501] ++ el2Sites r ++ (if pmuConstrained r then [496, 499] else [])

def pmuMaskSites (r : Regs) : List Nat := 502 :: pmuAccessibleSites r

end
end IsaWitness.Std.SysTable
