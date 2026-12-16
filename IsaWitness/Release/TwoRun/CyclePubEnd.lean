/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CyclePub
public import IsaWitness.Release.TwoRun.CycleEndOcc

/-!
# `Release.TwoRun.CyclePubEnd`: `cyclePub` extended for the cycle end (C6 2a.4b)

`cyclePubE` = `cyclePub` ++ `endReads` (the instruction word and encoding, `BTypeNext`,
`PSTATE.BTYPE`/`IT`, `__BranchTaken`, `ShouldAdvanceIT`) ++ `PSTATE.SS`, `MDCR_EL2`, `_HDCR`,
`ShouldAdvanceSS`: control flow, code and debug configuration, no data (`NZCV` stays out).
`cyclePubE_joint`: it still meets every public-side condition `cyclePub_joint` lists, and also
those of the cycle end (`userEnd_spair_discharged`: `endReads`, `ssReads`, `ShouldAdvanceSS`
public; each public location inside or disjoint from `endFp`). All by `decide`.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun (fetchAddrFp condFp midRestFp endFp endReads ssReads)
set_option autoImplicit false
set_option maxRecDepth 100000

/-- `cyclePub` plus the cycle end's reads. -/
@[expose] noncomputable def cyclePubE : List Loc :=
  cyclePub ++ endReads ++
    [.pstate .SS, .bBitVec_64 .MDCR_EL2, .bBitVec_32 ._HDCR, .field .ShouldAdvanceSS]

theorem cyclePub_sub_E : ∀ l ∈ cyclePub, l ∈ cyclePubE := fun l hl => by
  simp only [cyclePubE, List.mem_append]; exact Or.inl (Or.inl hl)

theorem cyclePubE_joint :
    (∀ l ∈ cyclePubE, (Loc.bBitVec_32 ._EDSCR).overlaps l = false) ∧
    (∀ l ∈ cyclePubE, l ∈ fetchAddrFp ∨ ∀ w ∈ fetchAddrFp, w.overlaps l = false) ∧
    (∀ l ∈ cyclePubE, ∀ w ∈ CycleAmbient, w.overlaps l = false) ∧
    (∀ l ∈ cyclePubE, ∀ v ∈ condFp, v.overlaps l = false) ∧
    (∀ l ∈ cyclePubE, l ∈ midRestFp ∨ ∀ v ∈ midRestFp, v.overlaps l = false) ∧
    (∀ l ∈ cyclePubE, Forms.TwoRun.isVlow l = false) ∧
    (∀ l ∈ cyclePubE, l ∈ endFp ∨ ∀ w ∈ endFp, w.overlaps l = false) ∧
    (∀ l ∈ endReads, l ∈ cyclePubE) ∧ (∀ l ∈ ssReads, l ∈ cyclePubE) ∧
    Loc.field .ShouldAdvanceSS ∈ cyclePubE ∧ Forms.TwoRun.subclassLoc ∉ cyclePubE := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

end IsaWitness.Release.TwoRun
