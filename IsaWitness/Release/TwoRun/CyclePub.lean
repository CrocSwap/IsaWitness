/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleMid
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.Forms.Export.TwoRun

/-!
# `Release.TwoRun.CyclePub`: one public set for the cycle frame and the load/ALU rules (D1678)

`cyclePub` (the GPRs, `_PC`, `readyLocs`, `Forms.TwoRun.sysReadsNs`, the translation controls and
`MDSCR_EL1`) meets at once the public-side conditions of the C6 cycle-frame pairings
(`userPrefix_spair`, `userFetchAddr_spair`, `userMid_spair`: `_EDSCR`, `CycleAmbient` and
`__currentCond` secret; each public location inside or disjoint from the fetch-address and mid
footprints) and the public-side premises of the state-invariant load rules (`Forms.TwoRun`
`*_ns`: `FeatureImpl`, `SEE`, `sysReadsNs`, the base register) and of the ALU rules (`hvl`: no
`vlow` location; the GPR operands), plus `translationControlLocs` and `MDSCR_EL1` for the memory
read (`MemPolicy.memReadLocs` minus `SPESampleSubclass`) (`cyclePub_joint`). The load rules then
take `SpeIdle` on the `sinv` side (no SPE sample in flight). `SPESampleSubclass` is not in
`cyclePub` (`subclass_not_cyclePub`): with all of `sysReads` public the cycle frame's
`CycleAmbient` condition fails (reviewer-2, `r2_amb_clash`).
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun (fetchAddrFp condFp midRestFp)
set_option autoImplicit false
set_option maxRecDepth 100000

/-- One concrete public register set for the C6 cycle and the load/ALU rules. -/
@[expose] noncomputable def cyclePub : List Loc :=
  (List.finRange 31).map Loc.gpr ++ [.field ._PC, .bBitVec_64 .MDSCR_EL1] ++
    Forms.TwoRun.readyLocs ++ Forms.TwoRun.sysReadsNs ++ ArchFacts.translationControlLocs

theorem cyclePub_edscr : ∀ l ∈ cyclePub, (Loc.bBitVec_32 ._EDSCR).overlaps l = false := by
  decide

theorem cyclePub_fetch :
    ∀ l ∈ cyclePub, l ∈ fetchAddrFp ∨ ∀ w ∈ fetchAddrFp, w.overlaps l = false := by
  decide

theorem cyclePub_amb : ∀ l ∈ cyclePub, ∀ w ∈ CycleAmbient, w.overlaps l = false := by
  decide

theorem cyclePub_cond : ∀ l ∈ cyclePub, ∀ v ∈ condFp, v.overlaps l = false := by
  decide

theorem cyclePub_mid :
    ∀ l ∈ cyclePub, l ∈ midRestFp ∨ ∀ v ∈ midRestFp, v.overlaps l = false := by
  decide

theorem cyclePub_vlow : ∀ l ∈ cyclePub, Forms.TwoRun.isVlow l = false := by
  decide

theorem subclass_not_cyclePub : Forms.TwoRun.subclassLoc ∉ cyclePub := by
  decide

/-- The joint satisfiability check: `cyclePub` meets the public-side conditions of the C6 cycle
frame and of the state-invariant load (`_ns`) and ALU rules at once. -/
theorem cyclePub_joint :
    (∀ l ∈ cyclePub, (Loc.bBitVec_32 ._EDSCR).overlaps l = false) ∧
    (∀ l ∈ cyclePub, l ∈ fetchAddrFp ∨ ∀ w ∈ fetchAddrFp, w.overlaps l = false) ∧
    (∀ l ∈ cyclePub, ∀ w ∈ CycleAmbient, w.overlaps l = false) ∧
    (∀ l ∈ cyclePub, ∀ v ∈ condFp, v.overlaps l = false) ∧
    (∀ l ∈ cyclePub, l ∈ midRestFp ∨ ∀ v ∈ midRestFp, v.overlaps l = false) ∧
    Loc.field ._PC ∈ cyclePub ∧ Loc.field .FeatureImpl ∈ cyclePub ∧ Loc.bInt .SEE ∈ cyclePub ∧
    (∀ i, Loc.gpr i ∈ cyclePub) ∧
    (∀ l ∈ Forms.TwoRun.sysReadsNs, l ∈ cyclePub) ∧
    (∀ l ∈ Forms.TwoRun.readyLocs, l ∈ cyclePub) ∧
    (∀ l ∈ ArchFacts.translationControlLocs, l ∈ cyclePub) ∧
    Loc.bBitVec_64 .MDSCR_EL1 ∈ cyclePub ∧
    (∀ l ∈ cyclePub, Forms.TwoRun.isVlow l = false) := by
  refine ⟨cyclePub_edscr, cyclePub_fetch, cyclePub_amb, cyclePub_cond, cyclePub_mid,
    by decide, by decide, by decide, fun i => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_,
    by decide, cyclePub_vlow⟩
  · simp [cyclePub]
  · simp only [cyclePub, List.mem_append]; exact Or.inl (Or.inr hl)
  · simp only [cyclePub, List.mem_append]; exact Or.inl (Or.inl (Or.inr hl))
  · simp only [cyclePub, List.mem_append]; exact Or.inr hl

end IsaWitness.Release.TwoRun
