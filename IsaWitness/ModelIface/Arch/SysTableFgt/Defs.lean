/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.SysTableRows
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Fine-grained EL0 system-register traps and exact TPIDR/TPIDRRO rows. -/
-- CORE: factor the source FGT checks, preserving the exact EL2 query sites and exception-entry
-- state.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.SysTable
noncomputable section

omit hMF in
def fgtModel (scr : BitVec 64) (trap : BitVec 1) : SailM Bool := do
  pure ((← do
    if ((← do
      if ((← do
        if (← EL2Enabled ()) then
          (do
            let h₁ ← readReg Register.HCR_EL2
            let h₂ ← readReg Register.HCR_EL2
            pure ((_get_HCR_EL2_Type_E2H h₁ +++ _get_HCR_EL2_Type_TGE h₂) != 0b11#2))
        else pure false)) then IsFeatureImplemented .FEAT_FGT else pure false)) then
      pure ((← do let el3 ← HaveEL EL3; pure (!el3)) || (_get_SCR_EL3_Type_FGTEn scr == 1#1))
    else pure false) && (trap == 1#1))

omit hMF in
def fgtAt (r : Regs) (trap : BitVec 1) : Bool :=
  el2At r && !hostBits r && featureAt r .FEAT_FGT &&
    (!hasEL3 r || _get_SCR_EL3_Type_FGTEn (Register.SCR_EL3.get r) == 1#1) && trap == 1#1

omit hMF in
def tpidrReadBit (r : Regs) : BitVec 1 :=
  _get_HFGRTR_EL2_Type_TPIDR_EL0 (Register.HFGRTR_EL2.get r)

omit hMF in
def tpidrroReadBit (r : Regs) : BitVec 1 :=
  _get_HFGRTR_EL2_Type_TPIDRRO_EL0 (Register.HFGRTR_EL2.get r)

omit hMF in
def tpidrWriteBit (r : Regs) : BitVec 1 :=
  _get_HFGWTR_EL2_Type_TPIDR_EL0 (Register.HFGWTR_EL2.get r)

omit hMF in
def dczidReadBit (r : Regs) : BitVec 1 :=
  _get_HFGRTR_EL2_Type_DCZID_EL0 (Register.HFGRTR_EL2.get r)

omit hMF in
def fgtReadSites (r : Regs) : List Nat := [2895, 2896] ++ el2Sites r

omit hMF in
def fgtWriteSites (r : Regs) : List Nat := writeSites r ++ el2Sites r

open Forms.AddSubShift
open IsaWitness.Std.UserView.LocAlg

omit hMF in
def tpidrWriteRow : SysRow :=
  writeRow UserSysReg.tpidr_el0 rfl [.bBitVec_64 .TPIDR_EL0] Register.TPIDR_EL0.set
    (fun v r => by simp [Register.TPIDR_EL0, Loc.copy, Footprint.restore, RegisterRef.set,
      Regs.ref_BitVec_64, regmap_set_set, regmap_set_self])
    (fun r => writeReady r && !fgtAt r (tpidrWriteBit r)) fgtWriteSites

end
end IsaWitness.Std.SysTable
