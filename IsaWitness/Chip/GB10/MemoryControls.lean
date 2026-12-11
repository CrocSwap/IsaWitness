/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VheWitness
public import IsaWitness.Std.Kit.LoadStore.Align
public import IsaWitness.Std.Kit.Memory.Internal.AccDescEL0

@[expose] public section

/-! GB10 EL0 load/store control facts for the VHE Linux deployment. -/

open Sail ArmFull ArmFull.Functions IsaWitness.Std

namespace IsaWitness.Chip.GB10

set_option autoImplicit false

/-- Both GB10 core types implement MPAM v1.1 and lack the v0.1 encoding. -/
theorem gb10_mpam_features {r : Regs} (m : MatchesChipFull gb10 r) :
    featureAt r .FEAT_MPAM = true ∧ featureAt r .FEAT_MPAMv1p1 = true ∧
    featureAt r .FEAT_MPAMv0p1 = false := by
  have hm := matchesChip_of_full m
  exact ⟨featureAt_of_commonFeature hm (by decide), featureAt_of_commonFeature hm (by decide),
    featureAt_of_commonFeature hm (by decide)⟩

theorem gb10_no_tme {r : Regs} (m : MatchesChipFull gb10 r) : featureAt r .FEAT_TME = false :=
  featureAt_of_commonFeature (matchesChip_of_full m) (by decide)

/-- Transaction state does not affect the access descriptor when the PE lacks TME. -/
theorem gb10_tmeFlag_off {r : Regs} (m : MatchesChipFull gb10 r) : Mem.tmeFlag r = false := by
  simp [Mem.tmeFlag, gb10_no_tme m]

/-- The low five mode bits Linux uses for its AArch64 EL0t context. -/
def pstateMode (r : Regs) : BitVec 5 :=
  r.PSTATE.nRW +++ r.PSTATE.EL +++ (0#1) +++ r.PSTATE.SP

theorem pstateSp_of_el0t {r : Regs} (mode : pstateMode r = 0#5) : r.PSTATE.SP = 0#1 := by
  have h := congrArg (fun bits : BitVec 5 => bits.extractLsb' 0 1) mode
  have low : (pstateMode r).extractLsb' 0 1 = r.PSTATE.SP := by
    let upper : BitVec 4 := BitVec.append (BitVec.append r.PSTATE.nRW r.PSTATE.EL) (0#1)
    exact BitVec.extractLsb'_append_eq_right (a := upper) (b := r.PSTATE.SP)
  rwa [low] at h

/-- EL0t supplies the stack selector of a load/store footprint. The other
locations can come from the caller's register frame. -/
theorem agree_of_el0t_sp {ls : List Loc} {r t : Regs}
    (rMode : pstateMode r = 0#5) (tMode : pstateMode t = 0#5)
    (frame : ∀ l ∈ ls, l ≠ Loc.pstate .SP → l.copy r t = t) : Agree ls r t := by
  intro l hl
  by_cases sp : l = Loc.pstate .SP
  · subst l
    have hs := (pstateSp_of_el0t rMode).trans (pstateSp_of_el0t tMode).symm
    simp only [Loc.copy, PField.get, PField.set, hs]
  · exact frame l hl sp

/-- Both stack-alignment enables are in the signed SCTLR mask. -/
theorem vheSctlr_stackAlignment {word : BitVec 64} (h : vheSctlrMask.holds word) :
    _get_SCTLRType_SA word = 1#1 ∧ _get_SCTLRType_SA0 word = 1#1 := by
  have sa := congrArg (fun w : BitVec 64 => w.extractLsb' 3 1) h
  have sa0 := congrArg (fun w : BitVec 64 => w.extractLsb' 4 1) h
  simp only [BitVec.extractLsb'_and] at sa sa0
  change word.extractLsb' 3 1 &&& 1#1 = 1#1 at sa
  change word.extractLsb' 4 1 &&& 1#1 = 1#1 at sa0
  have andOne (x : BitVec 1) : x &&& 1#1 = x := BitVec.and_allOnes
  simp only [andOne] at sa sa0
  exact ⟨sa, sa0⟩

/-- The VHE branch of the EL0 alignment check uses the signed host SCTLR bank. -/
theorem gb10_vhe_spBad {r : Regs} (host : SimdAccess.hostAt r = true)
    (sctlr : vheSctlrMask.holds (Register.SCTLR_EL2.get r)) :
    LdstKit.spBad r = (r.SP_EL0 != Align_bits r.SP_EL0 16) := by
  have sa0 := (vheSctlr_stackAlignment sctlr).2
  simp only [LdstKit.spBad, LdstKit.sctlr0, host, ↓reduceIte, sa0]
  rfl

/-- The existing witness starts in the mode used by the kernel's AArch64 EL0t context. -/
theorem vheWitness_el0tMode (see : Int) : pstateMode (vheWitness see).regs = 0#5 := by
  have el : (vheWitness see).regs.PSTATE.EL = 0#2 := rfl
  have width : (vheWitness see).regs.PSTATE.nRW = 0#1 := rfl
  have sp : (vheWitness see).regs.PSTATE.SP = 0#1 := rfl
  simp only [pstateMode, el, width, sp]
  decide


end IsaWitness.Chip.GB10
