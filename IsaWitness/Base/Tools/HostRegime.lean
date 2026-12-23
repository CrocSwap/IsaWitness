/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.HostRegime
public import IsaWitness.Base.Interface.Readiness

public section

/-!
# The registers behind the host-regime test and the memory-attribute condition

A register update that keeps the listed registers keeps `host0R` and `MairEncodingsWellFormed`.
-/
open IsaWitness.ModelIface.Model
set_option autoImplicit false

namespace IsaWitness.Std.Leak.WalkRegime
open IsaWitness.Std IsaWitness.Std.Regime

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

namespace IsaWitness.Std
open IsaWitness.ModelIface

/-- `MairEncodingsWellFormed` depends only on the registers listed here. -/
theorem MairEncodingsWellFormed.congr {r r' : Regs} (h : MairEncodingsWellFormed r)
    (hf : r'.FeatureImpl = r.FeatureImpl)
    (hscr3 : r'.bank_BitVec_64 .SCR_EL3 = r.bank_BitVec_64 .SCR_EL3)
    (hhcr : r'.bank_BitVec_64 .HCR_EL2 = r.bank_BitVec_64 .HCR_EL2)
    (hscr : r'.bank_BitVec_32 .SCR = r.bank_BitVec_32 .SCR)
    (hmair1 : r'.bank_BitVec_64 .MAIR_EL1 = r.bank_BitVec_64 .MAIR_EL1)
    (hmair2 : r'.bank_BitVec_64 .MAIR_EL2 = r.bank_BitVec_64 .MAIR_EL2) :
    MairEncodingsWellFormed r' := by
  have hfa : ∀ f, featureAt r' f = featureAt r f := fun f => by simp only [featureAt, hf]
  have h1 : Register.MAIR_EL1.get r' = Register.MAIR_EL1.get r := hmair1
  have h2 : Register.MAIR_EL2.get r' = Register.MAIR_EL2.get r := hmair2
  have h0 := Leak.WalkRegime.host0R_congr hf hscr3 hhcr hscr
  unfold MairEncodingsWellFormed MairByteOk at h ⊢
  simpa only [hfa, h0, h1, h2] using h

end IsaWitness.Std
