/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.SimdAccess

@[expose] public section

/-!
# Pointer-authentication readiness (v2.5)

The census atom `pacTxSZ`: in the EL0 translation regime the address-size fields T0SZ and T1SZ are at least 10.
Pointer authentication computes `bottom_PAC_bit = 64 - TxSZ` and asserts it is below 55 when top-byte ignore is
on, and the model uses the raw TxSZ under `Constraint_NONE`; so the bound is a configuration input owned by the OS,
not a model fact. The regime is EL2&0 for a VHE host (`SimdAccess.hostAt`), EL1&0 otherwise.

Kept out of `CensusReady`, so existing readiness proofs are unchanged; pointer-authentication forms take it as a
premise. On GB10 it follows from `vheHostTxsz` (T0SZ = T1SZ = 16) through `pacTxSZ_of_host`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std

/-- The translation control register of the EL0 regime. -/
def el0Tcr (r : Regs) : BitVec 64 :=
  if SimdAccess.hostAt r then Register.TCR_EL2.get r else Register.TCR_EL1.get r

/-- (v2.5, census atom `pacTxSZ`) The EL0 regime's T0SZ and T1SZ are at least 10. -/
def PacTxSZWellFormed (r : Regs) : Prop :=
  10 ≤ ((el0Tcr r).extractLsb' 0 6).toNat ∧ 10 ≤ ((el0Tcr r).extractLsb' 16 6).toNat

instance (r : Regs) : Decidable (PacTxSZWellFormed r) := by unfold PacTxSZWellFormed; infer_instance

end IsaWitness.Std
