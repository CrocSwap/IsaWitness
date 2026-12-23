/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Base.Interface.Features

@[expose] public noncomputable section

/-!
# Whether EL0 runs in the EL2&0 host regime

`host0R r` is the value of the model's `ELIsInHost(EL0)` as a function of the registers. It reads
FeatureImpl, SCR_EL3, SCR and HCR_EL2 (`host0R_congr`). `Leak.WalkRegime.host0_fst` proves that it
is the value of `Regime.elIsInHost0`, which transcribes the model function with its draws.
-/
set_option autoImplicit false

namespace IsaWitness.Std.Regime
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface

/-- `HaveEL`. -/
def haveEL (r : Regs) (el : BitVec 2) : Bool :=
  if el == EL0 || el == EL1 then true
  else if el == EL2 then featureAt r .FEAT_AA64EL2 || featureAt r .FEAT_AA32EL2
  else featureAt r .FEAT_AA64EL3 || featureAt r .FEAT_AA32EL3

/-- `HaveAArch64`. -/
def haveAArch64 (r : Regs) : Bool :=
  featureAt r .FEAT_AA64EL0 || featureAt r .FEAT_AA64EL1 || featureAt r .FEAT_AA64EL2 || featureAt r
      .FEAT_AA64EL3

/-- `HaveAArch32EL`. -/
def haveAArch32EL (r : Regs) (el : BitVec 2) : Bool :=
  if el == EL0 then featureAt r .FEAT_AA32EL0
  else if el == EL1 then featureAt r .FEAT_AA32EL1
  else if el == EL2 then featureAt r .FEAT_AA32EL2
  else featureAt r .FEAT_AA32EL3

/-- `SCR_GEN_read` (EL3 present): the draw at site 490 is overwritten. -/
def scrGen (r : Regs) : BitVec 64 :=
  Mk_SCRType (if haveAArch64 r then Register.SCR_EL3.get r else Sail.BitVec.zeroExtend
      (Register.SCR.get r) 64)

end IsaWitness.Std.Regime

namespace IsaWitness.Std.Leak.WalkRegime
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Regime

/-- `IsSecureBelowEL3`, value. -/
def secBelowR (r : Regs) : Bool :=
  if haveEL r EL3 then _get_SCRType_NS (scrGen r) == 0#1
  else if haveEL r EL2 && (!featureAt r .FEAT_SEL2 || !haveAArch64 r) then false
  else true

/-- `ELUsingAArch32 el`, value, for `el ≠ EL0`. -/
def elUsingR (el : BitVec 2) (r : Regs) : Bool :=
  let secure := secBelowR r
  if !haveAArch32EL r el then false
  else if secure && el == EL2 then false
  else if !haveAArch64 r then true
  else
    let scr3 := Register.SCR_EL3.get r
    let hcr := Register.HCR_EL2.get r
    let below : Bool :=
      if haveEL r EL3 && (!secure || !featureAt r .FEAT_SEL2 || _get_SCR_EL3_Type_EEL2 scr3 == 0#1)
      then _get_SCR_EL3_Type_RW scr3 == 0#1 else false
    let atEl1 : Bool :=
      if below then true
      else if haveEL r EL2 &&
          (!secure || (featureAt r .FEAT_SEL2 && _get_SCR_EL3_Type_EEL2 scr3 == 1#1)) &&
          !(featureAt r .FEAT_VHE && (_get_HCR_EL2_Type_E2H hcr +++ _get_HCR_EL2_Type_TGE hcr) ==
            0b11#2)
      then _get_HCR_EL2_Type_RW hcr == 0#1 else false
    (below && el != EL3) || (atEl1 && (el == EL1 || el == EL0))

/-- `EL2Enabled`, value. -/
def el2EnabledR (r : Regs) : Bool :=
  if haveEL r EL2 then
    if !haveEL r EL3 then true
    else if _get_SCRType_NS (scrGen r) == 1#1 then true
    else featureAt r .FEAT_SEL2 && !elUsingR EL3 r && _get_SCR_EL3_Type_EEL2
        (Register.SCR_EL3.get r) == 1#1
  else false

/-- `ELIsInHost EL0`, value. -/
def host0R (r : Regs) : Bool :=
  featureAt r .FEAT_VHE && !elUsingR EL2 r && el2EnabledR r &&
    ((_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) +++ _get_HCR_EL2_Type_TGE
      (Register.HCR_EL2.get r)) == 0b11#2)

/-- `host0R` depends only on the registers listed here. -/
theorem host0R_congr {r r' : Regs} (hf : r'.FeatureImpl = r.FeatureImpl)
    (hscr3 : r'.bank_BitVec_64 .SCR_EL3 = r.bank_BitVec_64 .SCR_EL3)
    (hhcr : r'.bank_BitVec_64 .HCR_EL2 = r.bank_BitVec_64 .HCR_EL2)
    (hscr : r'.bank_BitVec_32 .SCR = r.bank_BitVec_32 .SCR) : host0R r' = host0R r := by
  have hfa : ∀ f, featureAt r' f = featureAt r f := fun f => by simp only [featureAt, hf]
  have h1 : Register.SCR_EL3.get r' = Register.SCR_EL3.get r := hscr3
  have h2 : Register.HCR_EL2.get r' = Register.HCR_EL2.get r := hhcr
  have h3 : Register.SCR.get r' = Register.SCR.get r := hscr
  simp only [host0R, el2EnabledR, elUsingR, secBelowR, scrGen, haveEL, haveAArch64, haveAArch32EL,
    hfa, h1, h2, h3]

end IsaWitness.Std.Leak.WalkRegime
