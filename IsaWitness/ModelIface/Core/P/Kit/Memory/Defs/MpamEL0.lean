/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.P.Model.EndOfDecode

@[expose] public section

-- CORE: MPAM information of an EL0 access, as a function of the registers.
/-!
# MPAM information at EL0

`GenMPAMcurEL` at EL0, on a user-ready state, as a pure function of the registers (`mpam0`) and the
list of draw
sites it advances (`mpamSites`): every draw on its paths is overwritten before use, and every branch
reads only
registers. Used by the access-descriptor programs (schema v2.3.1b, F2).

Each `_run` lemma fixes the register file `r` (with no AArch32 above EL0 and AArch64 at EL0) and
holds for every state
with those registers.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem

noncomputable section

/-! ## Register views -/









/-! ## Alternative PARTID spaces at EL0 -/








/-! ## PARTID and PMG generation (EL0, or EL1 under `GSTAPP_PLK`; data accesses outside streaming
  mode) -/




















/-! ## `GenMPAMatEL` for general-purpose data accesses at EL0 -/














/-! ## Component equations -/

variable (r : Regs) (h32 : noAArch32Above r) (h64 : featureAt r .FEAT_AA64EL0 = true)

end

end IsaWitness.Std.Mem
