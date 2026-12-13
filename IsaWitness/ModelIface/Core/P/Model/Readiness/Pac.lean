/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Readiness.Pac.Defs
import IsaWitness.ModelIface.Core.P.Model.Readiness.Pac.Defs
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess

@[expose] public noncomputable section

/-!
# Pointer-authentication readiness (v2.5)

The census atom `pacTxSZ`: in the EL0 translation regime the address-size fields T0SZ and T1SZ are
at least 10.
Pointer authentication computes `bottom_PAC_bit = 64 - TxSZ` and asserts it is below 55 when
top-byte ignore is
on, and the model uses the raw TxSZ under `Constraint_NONE`; so the bound is a configuration input
owned by the OS,
not a model fact. The regime is EL2&0 for a VHE host (`SimdAccess.hostAt`), EL1&0 otherwise.

Kept out of `CensusReady`, so existing readiness proofs are unchanged; pointer-authentication forms
take it as a
premise. On GB10 it follows from `vheHostTxsz` (T0SZ = T1SZ = 16) through `pacTxSZ_of_host`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std

/-- A VHE host whose TCR_EL2 has T0SZ = T1SZ = 16 meets the atom (the shape of `vheHostTxsz`). -/
theorem pacTxSZ_of_host {r : Regs} (h : SimdAccess.hostAt r = true)
    (t0 : (Register.TCR_EL2.get r).extractLsb' 0 6 = 16#6) (t1 : (Register.TCR_EL2.get
        r).extractLsb' 16 6 = 16#6) :
    PacTxSZWellFormed r := by
  simp only [PacTxSZWellFormed, el0Tcr, h, if_true, t0, t1]
  decide

end IsaWitness.Std
