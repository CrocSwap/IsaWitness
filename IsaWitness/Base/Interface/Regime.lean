/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Base.Interface.EndOfDecode

public noncomputable section

/-!
# Exception-level, security and translation-regime queries at EL0

Total transcriptions of the model's `HaveEL`, `HaveAArch64`, `HaveAArch32EL`, `SCR_GEN_read`,
`IsSecureBelowEL3`, `ELStateUsingAArch32K` / `ELUsingAArch32`, `IsSecureEL2Enabled`, `EL2Enabled`,
`ELIsInHost EL0`, `S1TranslationRegime EL0`, `EffectiveTBI _ _ EL0`, `AddrTop _ _ EL0` and
`AArch64_BranchAddr _ EL0` as functions of the state, each with a run lemma
(`X s = .ok (f s).1 (f s).2`). Draw sites a path takes appear as `bumpState` in the result state; a
draw whose value is used (`drawBool`, `drawBit1`) reads the oracle at that site. Every function
leaves the registers unchanged (`_regs` lemmas). The assertions on these paths (an AArch32
translation regime) are discharged by `UserReady.noAArch32Above` (`addrTopOk_of_ready`);
`addrTopOk_rw` gives the same from SCR_EL3.RW = HCR_EL2.RW = 1.
-/
open IsaWitness.ModelIface.Model
set_option autoImplicit false
namespace IsaWitness.Std.Regime
open IsaWitness.ModelIface
set_option autoImplicit false
noncomputable section

/-- `HaveEL`. -/
@[expose]
def haveEL (r : Regs) (el : BitVec 2) : Bool :=
  if el == EL0 || el == EL1 then true
  else if el == EL2 then featureAt r .FEAT_AA64EL2 || featureAt r .FEAT_AA32EL2
  else featureAt r .FEAT_AA64EL3 || featureAt r .FEAT_AA32EL3

/-- `HaveAArch64`. -/
@[expose]
def haveAArch64 (r : Regs) : Bool :=
  featureAt r .FEAT_AA64EL0 || featureAt r .FEAT_AA64EL1 || featureAt r .FEAT_AA64EL2 || featureAt r
      .FEAT_AA64EL3

/-- `HaveAArch32EL`. -/
@[expose]
def haveAArch32EL (r : Regs) (el : BitVec 2) : Bool :=
  if el == EL0 then featureAt r .FEAT_AA32EL0
  else if el == EL1 then featureAt r .FEAT_AA32EL1
  else if el == EL2 then featureAt r .FEAT_AA32EL2
  else featureAt r .FEAT_AA32EL3

/-- `SCR_GEN_read` (EL3 present): the draw at site 490 is overwritten. -/
@[expose]
def scrGen (r : Regs) : BitVec 64 :=
  Mk_SCRType (if haveAArch64 r then Register.SCR_EL3.get r else Sail.BitVec.zeroExtend
      (Register.SCR.get r) 64)

/-- `IsSecureBelowEL3`, as (value, state). -/
@[expose]
def isSecureBelowEL3 (s : State) : Bool × State :=
  if haveEL s.regs EL3 then (_get_SCRType_NS (scrGen s.regs) == 0#1, bumpState 490 s)
  else if haveEL s.regs EL2 && (!featureAt s.regs .FEAT_SEL2 || !haveAArch64 s.regs) then (false, s)
  else (true, s)

/-- The value the oracle gives a Boolean draw at the next occurrence of `site`. -/
@[expose] def drawBool (site : Nat) (s : State) : Bool :=
  oracleChoiceSource.chooseAt .bool (nextLabel site s) s.choiceState

/-- `ELStateUsingAArch32K el secure`: ((known, aarch32), state). -/
@[expose]
def elK (el : BitVec 2) (secure : Bool) (s : State) : (Bool × Bool) × State :=
  let r := s.regs
  if !haveAArch32EL r el then ((true, false), s)
  else if secure && el == EL2 then ((true, false), s)
  else if !haveAArch64 r then ((true, true), s)
  else
    let v0 := drawBool 8 s
    let s1 := bumpState 8 s
    let scr3 := Register.SCR_EL3.get r
    let hcr := Register.HCR_EL2.get r
    let below : Bool :=
      if haveEL r EL3 && (!secure || !featureAt r .FEAT_SEL2 || _get_SCR_EL3_Type_EEL2 scr3 == 0#1)
      then _get_SCR_EL3_Type_RW scr3 == 0#1 else false
    let atEl1 : Bool :=
      if below then true
      else if haveEL r EL2 && (!secure || (featureAt r .FEAT_SEL2 && _get_SCR_EL3_Type_EEL2 scr3 ==
          1#1)) &&
          !(featureAt r .FEAT_VHE && (_get_HCR_EL2_Type_E2H hcr +++ _get_HCR_EL2_Type_TGE hcr) ==
              0b11#2)
      then _get_HCR_EL2_Type_RW hcr == 0#1 else false
    let ak : Bool × Bool :=
      if el == EL0 && !atEl1 then
        (if r.PSTATE.EL == EL0 then (r.PSTATE.nRW == 1#1, true) else (v0, false))
      else ((below && el != EL3) || (atEl1 && (el == EL1 || el == EL0)), true)
    if !ak.2 then ((ak.2, drawBool 8 s1), bumpState 8 s1) else ((ak.2, ak.1), s1)

/-- `ELUsingAArch32 el` for `el ≠ EL0`: (value, state). -/
@[expose]
def elUsing (el : BitVec 2) (s : State) : Bool × State :=
  let p := isSecureBelowEL3 s
  let q := elK el p.1 (bumpState 488 (bumpState 487 p.2))
  (q.1.2, q.2)

/-- `IsSecureEL2Enabled`. -/
@[expose]
def isSecureEL2Enabled (s : State) : Bool × State :=
  if haveEL s.regs EL2 && featureAt s.regs .FEAT_SEL2 then
    if haveEL s.regs EL3 then
      let p := elUsing EL3 s
      (!p.1 && _get_SCR_EL3_Type_EEL2 (Register.SCR_EL3.get s.regs) == 1#1, p.2)
    else (true, s)
  else (false, s)

/-- `EL2Enabled`. -/
@[expose]
def el2Enabled (s : State) : Bool × State :=
  if haveEL s.regs EL2 then
    if !haveEL s.regs EL3 then (true, s)
    else if _get_SCRType_NS (scrGen s.regs) == 1#1 then (true, bumpState 490 s)
    else isSecureEL2Enabled (bumpState 490 s)
  else (false, s)

/-- `ELIsInHost EL0`. -/
@[expose]
def elIsInHost0 (s : State) : Bool × State :=
  if !featureAt s.regs .FEAT_VHE then (false, s)
  else
    let p := elUsing EL2 s
    if p.1 then (false, p.2)
    else
      let q := el2Enabled p.2
      if q.1 then
        let hcr := Register.HCR_EL2.get s.regs
        ((_get_HCR_EL2_Type_E2H hcr +++ _get_HCR_EL2_Type_TGE hcr) == 0b11#2, q.2)
      else (false, q.2)

/-- `S1TranslationRegime EL0`. -/
@[expose]
def s1Regime0 (s : State) : BitVec 2 × State :=
  let p : Bool × State :=
    if haveEL s.regs EL3 then
      let u := elUsing EL3 s
      if u.1 then (_get_SCR_Type_NS (Register.SCR.get s.regs) == 0#1, u.2) else (false, u.2)
    else (false, s)
  if p.1 then (EL3, p.2)
  else
    let q : Bool × State := if featureAt p.2.regs .FEAT_VHE then elIsInHost0 p.2 else (false, p.2)
    (if q.1 then EL2 else EL1, q.2)

/-- The oracle's value for a 1-bit draw at the next occurrence of `site`. -/
@[expose] def drawBit1 (site : Nat) (s : State) : BitVec 1 :=
  oracleChoiceSource.chooseAt (.bitvector 1) (nextLabel site s) s.choiceState

@[expose]
def bit55 (addr : BitVec 64) : Bool :=
    BitVec.setWidth 1 (BitVec.join1 [BitVec.access addr 55]) == 1#1

/-- State after the two TBI draws and the regime query. -/
@[expose]
def tbiPre (s : State) : BitVec 2 × State := s1Regime0 (bumpState 568 (bumpState 567 s))

/-- The assertion `EffectiveTBI` makes: the regime is not AArch32. -/
@[expose] def effTbiOk (s : State) : Bool := !(elUsing (tbiPre s).1 (tbiPre s).2).1

/-- `(tbi, tbid)` and state, after the regime is known. -/
@[expose]
def tbiPair (addr : BitVec 64) (s : State) : (BitVec 1 × BitVec 1) × State :=
  let r := s.regs
  let tbid0 := drawBit1 568 (bumpState 567 s)
  let tbi0 := drawBit1 567 s
  let regime := (tbiPre s).1
  let u := elUsing regime (tbiPre s).2
  let pac := featureAt r .FEAT_PAuth
  let b := bit55 addr
  if regime == EL1 then
    let tcr := Register.TCR_EL1.get r
    ((if b then _get_TCR_EL1_Type_TBI1 tcr else _get_TCR_EL1_Type_TBI0 tcr,
      if pac then (if b then _get_TCR_EL1_Type_TBID1 tcr else _get_TCR_EL1_Type_TBID0 tcr) else
          tbid0), u.2)
  else if regime == EL2 then
    let h : Bool × State := if featureAt r .FEAT_VHE then elIsInHost0 u.2 else (false, u.2)
    let tcr := Register.TCR_EL2.get r
    if h.1 then
      ((if b then _get_TCR_EL2_Type_TBI1 tcr else _get_TCR_EL2_Type_TBI0 tcr,
        if pac then (if b then _get_TCR_EL2_Type_TBID1 tcr else _get_TCR_EL2_Type_TBID0 tcr) else
            tbid0), h.2)
    else ((_get_TCR_EL2_Type_TBI tcr, if pac then _get_TCR_EL2_Type_TBID tcr else tbid0), h.2)
  else if regime == EL3 then
    let tcr := Register.TCR_EL3.get r
    ((_get_TCR_EL3_Type_TBI tcr, if pac then _get_TCR_EL3_Type_TBID tcr else tbid0), u.2)
  else ((tbi0, tbid0), u.2)

/-- `EffectiveTBI addr isInstr EL0`. -/
@[expose]
def effTbi0 (addr : BitVec 64) (isInstr : Bool) (s : State) : BitVec 1 × State :=
  let p := tbiPair addr s
  ((if p.1.1 == 1#1 && (!featureAt s.regs .FEAT_PAuth || p.1.2 == 0#1 || !isInstr) then 1#1 else
      0#1), p.2)

/-- The assertions `AddrTop _ _ EL0` makes hold. -/
@[expose] def addrTopOk (s : State) : Bool :=
  let u := elUsing (s1Regime0 s).1 (s1Regime0 s).2
  u.1 || effTbiOk u.2

/-- `AddrTop addr isInstr EL0`. -/
@[expose]
def addrTop0 (addr : BitVec 64) (isInstr : Bool) (s : State) : Int × State :=
  let u := elUsing (s1Regime0 s).1 (s1Regime0 s).2
  if u.1 then (31, u.2)
  else
    let t := effTbi0 addr isInstr u.2
    (if t.1 == 1#1 then 55 else 63, t.2)

/-- `AArch64_BranchAddr v EL0`. -/
@[expose]
def branchAddr0 (v : BitVec 64) (s : State) : BitVec 64 × State :=
  let p := addrTop0 v true s
  if p.1 == 63 then (v, p.2)
  else
    let m := Sail.Int.toNatChecked p.1
    let neg := BitVec.setWidth 1 (BitVec.join1 [BitVec.access v m]) == 1#1
    (if neg then sign_extend (Sail.BitVec.extractLsb v m 0) 64 else Sail.BitVec.zeroExtend
        (Sail.BitVec.extractLsb v m 0) 64,
      p.2)

/-- No exception level above EL0 implements AArch32 (a sufficient register-bit condition for the
regime asserts). -/
@[expose]
def noAArch32Above (r : Regs) : Prop :=
  featureAt r .FEAT_AA32EL1 = false ∧ featureAt r .FEAT_AA32EL2 = false ∧ featureAt r .FEAT_AA32EL3
      = false

/-- The v2.3 readiness bits. -/
@[expose] def aa64RegimeBits (r : Regs) : Prop :=
  _get_SCR_EL3_Type_RW (Register.SCR_EL3.get r) = 1#1 ∧ _get_HCR_EL2_Type_RW (Register.HCR_EL2.get
      r) = 1#1

end
end IsaWitness.Std.Regime
