/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.LoadStore.Reads.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.Mem
open IsaWitness.Std
open IsaWitness.Std.Forms.AddSubShift (writeX64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- The 64-bit system registers the access descriptor and the alignment check read. -/
def sys64 : List Bank_BitVec_64 :=
  [.SCR_EL3, .HCR_EL2, .SCTLR_EL1, .SCTLR_EL2, .MPAM0_EL1, ._MPAM1_EL1, .MPAM2_EL2, ._MPAM3_EL3,
   .MPAMIDR_EL1, .MPAMHCR_EL2, .MPAMVPMV_EL2, .MPAMVPM0_EL2, .MPAMVPM1_EL2, .MPAMVPM2_EL2,
       .MPAMVPM3_EL2,
   .MPAMVPM4_EL2, .MPAMVPM5_EL2, .MPAMVPM6_EL2, .MPAMVPM7_EL2]

def sysReads : List Loc :=
  [.field .FeatureImpl, .field .SP_EL0, .field .TSTATE, .bBool .SPESampleInFlight, .bBitVec_8
      .SPESampleSubclass] ++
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

end IsaWitness.Std.LdstKit
