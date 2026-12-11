/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.Single
public import IsaWitness.Std.Model.Agree

@[expose] public section

/-! # LOAD/STORE kit: what the load/store programs read

`ldstReads`: the general registers, the BTI reads, and the system state the EL0 access descriptor (security
state, MPAM), the SP alignment check (SCTLR of the EL0 regime) and the SPE tail read. `SysEq` collects the
equalities two register files agreeing on `ldstReads` give, and `ldst_agree` proves a function of the
registers takes equal values on them. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.Mem
open IsaWitness.Std
open IsaWitness.Std.Forms.AddSubShift (writeX64 set_after)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

/-- The 64-bit system registers the access descriptor and the alignment check read. -/
def sys64 : List Bank_BitVec_64 :=
  [.SCR_EL3, .HCR_EL2, .SCTLR_EL1, .SCTLR_EL2, .MPAM0_EL1, ._MPAM1_EL1, .MPAM2_EL2, ._MPAM3_EL3,
   .MPAMIDR_EL1, .MPAMHCR_EL2, .MPAMVPMV_EL2, .MPAMVPM0_EL2, .MPAMVPM1_EL2, .MPAMVPM2_EL2, .MPAMVPM3_EL2,
   .MPAMVPM4_EL2, .MPAMVPM5_EL2, .MPAMVPM6_EL2, .MPAMVPM7_EL2]

def sysReads : List Loc :=
  [.field .FeatureImpl, .field .SP_EL0, .field .TSTATE, .bBool .SPESampleInFlight, .bBitVec_8 .SPESampleSubclass] ++
    sys64.map Loc.bBitVec_64

def ldstReads : List Loc := (List.finRange 31).map Loc.gpr ++ btiReads ++ sysReads

/-- What agreement on `ldstReads` gives. -/
structure SysEq (r r' : Regs) : Prop where
  feat : r.FeatureImpl = r'.FeatureImpl
  sp : r.SP_EL0 = r'.SP_EL0
  tstate : r.TSTATE = r'.TSTATE
  inflight : r.bank_Bool .SPESampleInFlight = r'.bank_Bool .SPESampleInFlight
  subclass : r.bank_BitVec_8 .SPESampleSubclass = r'.bank_BitVec_8 .SPESampleSubclass
  b64 : ∀ k ∈ sys64, r.bank_BitVec_64 k = r'.bank_BitVec_64 k

end
end IsaWitness.Std.LdstKit
