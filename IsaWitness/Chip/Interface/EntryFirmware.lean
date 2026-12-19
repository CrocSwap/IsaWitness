/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public section
namespace IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- EL3 controls supplied at the point of use. A physical core match alone
does not determine these bits. -/
structure EntryFirmware (r : Regs) : Prop where
  ns : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r) = 1#1
  gcsEn : _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get r) = 0#1
  esm : _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get r) = 0#1
  piEn : _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get r) = 0#1

end IsaWitness.Chip.GB10
