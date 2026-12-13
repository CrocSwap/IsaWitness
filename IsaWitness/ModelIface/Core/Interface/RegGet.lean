module
public import IsaWitness.ModelIface.Core.Interface.Vocab
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.RegGet ([F], C9 for Forms)

The register getters that Forms reads, as equations onto the register-bank fields. All hold by
`rfl` (C7), so Forms rewrites with these names instead of unfolding model getters (C9). The
19 `bank_BitVec_64` getters are v10 `LdstKit.sys64`.
-/
open Sail ArmFull IsaWitness.Std
set_option autoImplicit false

namespace IsaWitness.ModelIface.RegGet

theorem SCR_EL3_get (r : Regs) : Register.SCR_EL3.get r = r.bank_BitVec_64 .SCR_EL3 := rfl
theorem HCR_EL2_get (r : Regs) : Register.HCR_EL2.get r = r.bank_BitVec_64 .HCR_EL2 := rfl
theorem SCTLR_EL1_get (r : Regs) : Register.SCTLR_EL1.get r = r.bank_BitVec_64 .SCTLR_EL1 := rfl
theorem SCTLR_EL2_get (r : Regs) : Register.SCTLR_EL2.get r = r.bank_BitVec_64 .SCTLR_EL2 := rfl
theorem MPAM0_EL1_get (r : Regs) : Register.MPAM0_EL1.get r = r.bank_BitVec_64 .MPAM0_EL1 := rfl
theorem _MPAM1_EL1_get (r : Regs) : Register._MPAM1_EL1.get r = r.bank_BitVec_64 ._MPAM1_EL1 := rfl
theorem MPAM2_EL2_get (r : Regs) : Register.MPAM2_EL2.get r = r.bank_BitVec_64 .MPAM2_EL2 := rfl
theorem _MPAM3_EL3_get (r : Regs) : Register._MPAM3_EL3.get r = r.bank_BitVec_64 ._MPAM3_EL3 := rfl
theorem MPAMIDR_EL1_get (r : Regs) : Register.MPAMIDR_EL1.get r = r.bank_BitVec_64
    .MPAMIDR_EL1 := rfl
theorem MPAMHCR_EL2_get (r : Regs) : Register.MPAMHCR_EL2.get r = r.bank_BitVec_64
    .MPAMHCR_EL2 := rfl
theorem MPAMVPMV_EL2_get (r : Regs) : Register.MPAMVPMV_EL2.get r = r.bank_BitVec_64
    .MPAMVPMV_EL2 := rfl
theorem MPAMVPM0_EL2_get (r : Regs) : Register.MPAMVPM0_EL2.get r = r.bank_BitVec_64
    .MPAMVPM0_EL2 := rfl
theorem MPAMVPM1_EL2_get (r : Regs) : Register.MPAMVPM1_EL2.get r = r.bank_BitVec_64
    .MPAMVPM1_EL2 := rfl
theorem MPAMVPM2_EL2_get (r : Regs) : Register.MPAMVPM2_EL2.get r = r.bank_BitVec_64
    .MPAMVPM2_EL2 := rfl
theorem MPAMVPM3_EL2_get (r : Regs) : Register.MPAMVPM3_EL2.get r = r.bank_BitVec_64
    .MPAMVPM3_EL2 := rfl
theorem MPAMVPM4_EL2_get (r : Regs) : Register.MPAMVPM4_EL2.get r = r.bank_BitVec_64
    .MPAMVPM4_EL2 := rfl
theorem MPAMVPM5_EL2_get (r : Regs) : Register.MPAMVPM5_EL2.get r = r.bank_BitVec_64
    .MPAMVPM5_EL2 := rfl
theorem MPAMVPM6_EL2_get (r : Regs) : Register.MPAMVPM6_EL2.get r = r.bank_BitVec_64
    .MPAMVPM6_EL2 := rfl
theorem MPAMVPM7_EL2_get (r : Regs) : Register.MPAMVPM7_EL2.get r = r.bank_BitVec_64
    .MPAMVPM7_EL2 := rfl
theorem TSTATE_get (r : Regs) : Register.TSTATE.get r = r.TSTATE := rfl

end IsaWitness.ModelIface.RegGet
