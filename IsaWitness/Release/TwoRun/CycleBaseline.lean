/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemReadProof
public import IsaWitness.Release.TwoRun.CyclePub
public import IsaWitness.Cycle.Export.InstrFrameEdscr
public import IsaWitness.ModelIface.Step.Export.TwoRunCycle

/-!
# `Release.TwoRun.CycleBaseline`: cycle-invariant `SysBaseline` and `EDSCR` (D1712 WS9)

Resolves the `EDSCR.PipeAdv` / cycle-frame baseline issue (Reviewer-2 MED on C6 2a.1–2a.3 & WS4
MED-2):
* `pipeReg_preserves_edscr_low`: cites `IsaWitness.Std.Cycle.InstrFrame.prefix_edscr_low` to show
  `pipeReg.set ()` preserves every `EDSCR` bit below 25 (`STATUS` 5:0, `HDE` 14, `TDA` 21),
  exempting only bit 25 (`PipeAdv`) and bits 30:29 (`MDCCSR_EL0` TXfull/RXfull copy).
* `pipeReg_id_of_edscr_fixed` & `loadTableInv_pipeReg`: when the baseline `r₀` satisfies
  `EdscrFixed r₀` (`r₀._EDSCR = _update_EDSCR_Type_PipeAdv (Exception.edscrB r₀) 1#1`, i.e.,
  `PipeAdv = 1` and `EDSCR[30:29] = MDCCSR_EL0[30:29]`), `pipeReg.set ()` is literally the identity
  on every `SysBaseline r₀` state, so `LoadTableInv r₀ pubMem` is preserved across `userPrefix`.
* `cycleFrameWrites` & `CycleSysBaseline`: cycle-invariant system baseline exempting the registers
  written every cycle by `userPrefix` (`_EDSCR` bits 25/29/30), `userFetchAddr` (`fetchAddrFp`),
  `userMid` (`midRestFp`, `condFp`, `CycleAmbient`), `userEnd` (`InGuardedPage`, `BTypeNext`,
  `PSTATE.BTYPE`, `_PC`), and decode (`SEE`), while keeping `EDSCR` bits `< 25` fixed to `r₀`.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg)
open IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.TwoRun (fetchAddrSet fetchAddrFp fetchAddr_frames
  midRest midRestFp midRest_frames condSet condFp cond_frames pipe_frames)
set_option autoImplicit false

/-- Baseline condition on `r₀`: `_EDSCR` already has `PipeAdv = 1` and bits `30:29` matching
`MDCCSR_EL0[30:29]`, so `userPrefix`'s `pipeReg.set ()` is a no-op on `_EDSCR`. -/
@[expose] def EdscrFixed (r : Regs) : Prop :=
  Register._EDSCR.get r = _update_EDSCR_Type_PipeAdv (Exception.edscrB r) 1#1

/-- `pipeReg.set ()` preserves every `EDSCR` bit range below bit 25 (`STATUS`, `HDE`, `TDA`),
via `IsaWitness.Std.Cycle.InstrFrame.prefix_edscr_low`. -/
theorem pipeReg_preserves_edscr_low (r : Regs) {lo w : Nat} (h : lo + w ≤ 25) :
    (Register._EDSCR.get (pipeReg.set () r)).extractLsb' lo w =
      (Register._EDSCR.get r).extractLsb' lo w :=
  IsaWitness.Std.Cycle.InstrFrame.prefix_edscr_low r h

/-- `pipeReg.set ()` preserves `EDSCR.HDE` (bit 14). -/
theorem pipeReg_preserves_hde (r : Regs) :
    _get_EDSCR_Type_HDE (Register._EDSCR.get (pipeReg.set () r)) =
      _get_EDSCR_Type_HDE (Register._EDSCR.get r) :=
  pipeReg_preserves_edscr_low r (lo := 14) (w := 1) (by omega)

/-- `pipeReg.set ()` preserves `EDSCR.TDA` (bit 21). -/
theorem pipeReg_preserves_tda (r : Regs) :
    _get_EDSCR_Type_TDA (Register._EDSCR.get (pipeReg.set () r)) =
      _get_EDSCR_Type_TDA (Register._EDSCR.get r) :=
  pipeReg_preserves_edscr_low r (lo := 21) (w := 1) (by omega)

/-- `pipeReg.set ()` preserves `EDSCR.STATUS` (bits 5:0). -/
theorem pipeReg_preserves_status (r : Regs) :
    _get_EDSCR_Type_STATUS (Register._EDSCR.get (pipeReg.set () r)) =
      _get_EDSCR_Type_STATUS (Register._EDSCR.get r) :=
  pipeReg_preserves_edscr_low r (lo := 0) (w := 6) (by omega)

/-- When `EdscrFixed r` holds, `pipeReg.set () r = r`. -/
theorem pipeReg_id_of_edscr_fixed {r : Regs} (h : EdscrFixed r) :
    pipeReg.set () r = r := by
  unfold pipeReg
  dsimp only
  rw [← h]
  cases r with
  | mk =>
    simp [Register._EDSCR]
    ext k
    by_cases hk : k = ._EDSCR
    · subst hk; simp
    · simp [hk]

/-- When `EdscrFixed r₀` holds and `SysBaseline r₀ s.regs` holds, `pipeReg.set () s.regs = s.regs`,
so `LoadTableInv r₀ pubMem` is preserved across `userPrefix` (`pipeReg.set ()`). -/
theorem loadTableInv_pipeReg {r₀ : Regs} {pubMem : Nat → Prop} {s : State}
    (hfix : EdscrFixed r₀) (hlt : LoadTableInv r₀ pubMem s) :
    LoadTableInv r₀ pubMem { s with regs := pipeReg.set () s.regs } := by
  have hbase := hlt.baseline
  unfold SysBaseline UserContentRegsEq at hbase
  have hed : Register._EDSCR.get s.regs = Register._EDSCR.get r₀ := by
    have := congrArg Register._EDSCR.get hbase
    simpa [userContentOf, Register._EDSCR, Register.SEE] using this
  have hmd : Register.MDCCSR_EL0.get s.regs = Register.MDCCSR_EL0.get r₀ := by
    have := congrArg Register.MDCCSR_EL0.get hbase
    simpa [userContentOf, Register.MDCCSR_EL0, Register.SEE] using this
  have hfixS : EdscrFixed s.regs := by
    unfold EdscrFixed Exception.edscrB at hfix ⊢
    rw [hed, hmd]
    exact hfix
  have hid : pipeReg.set () s.regs = s.regs := pipeReg_id_of_edscr_fixed hfixS
  exact loadTableInv_of_regs_mem_eq hid rfl hlt

/-- Named list of registers written by the cycle frame (`userPrefix`, `userFetchAddr`, `userMid`,
`userEnd`, and decode `SEE`), coordinated with C6 (`tworun-f2b8`). -/
@[expose] def cycleFrameWrites : List Loc :=
  fetchAddrFp ++ midRestFp ++ condFp ++ CycleAmbient ++
    [.bBool .InGuardedPage, .field .BTypeNext, .pstate .BTYPE, .field ._PC, .bInt .SEE]

/-- Cycle-invariant system baseline: every location outside `cycleFrameWrites` (and outside EL0
user content GPRs/NZCV/SIMD) matches `r₀`, AND `EDSCR` bits below 25 (`STATUS`, `HDE`, `TDA`)
match `r₀`. -/
@[expose] def CycleSysBaseline (r₀ r : Regs) : Prop :=
  (∀ l : Loc, (∀ w ∈ cycleFrameWrites, w.overlaps l = false) →
    (∀ i : Fin 31, l ≠ .gpr i) → l ≠ .nzcv → (∀ i : Fin 32, l ≠ .z i ∧ l ≠ .vlow i) →
    (∀ i : Fin 16, l ≠ .p i) → l.copy r₀ r = r) ∧
  (∀ lo w : Nat, lo + w ≤ 25 →
    (Register._EDSCR.get r).extractLsb' lo w = (Register._EDSCR.get r₀).extractLsb' lo w)

theorem cycleSysBaseline_refl (r₀ : Regs) : CycleSysBaseline r₀ r₀ :=
  ⟨fun l _ _ _ _ _ => by
    have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
    exact hA.agree_of_frames (fp := []) (g := id) (fun _ => rfl) (fun _ hm => nomatch hm) r₀ l
      (List.mem_singleton_self l),
   fun _ _ _ => rfl⟩

private theorem cycleSysBaseline_of_frames {r₀ r : Regs} {fp : Footprint} {g : Regs → Regs}
    (hfr : fp.Frames g) (hsub : ∀ w ∈ fp, w ∈ cycleFrameWrites)
    (hed : ∀ lo w : Nat, lo + w ≤ 25 →
      (Register._EDSCR.get (g r)).extractLsb' lo w = (Register._EDSCR.get r).extractLsb' lo w)
    (hb : CycleSysBaseline r₀ r) : CycleSysBaseline r₀ (g r) := by
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  refine ⟨fun l hdisj hgpr hnz hzv hp => ?_, fun lo w hle => (hed lo w hle).trans (hb.2 lo w hle)⟩
  have h1 := hb.1 l hdisj hgpr hnz hzv hp
  have h2 : l.copy r (g r) = g r :=
    hA.agree_of_frames hfr (fun w hw => hdisj w (hsub w hw)) r l (List.mem_singleton_self l)
  exact hA.agree_trans (fun x hx => by simp at hx; subst hx; exact h1)
      (fun x hx => by simp at hx; subst hx; exact h2) l (List.mem_singleton_self l)

theorem cycleSysBaseline_pipeReg {r₀ r : Regs} (hb : CycleSysBaseline r₀ r) :
    CycleSysBaseline r₀ (pipeReg.set () r) :=
  cycleSysBaseline_of_frames pipe_frames
    (fun w hw => by
      simp only [List.mem_singleton] at hw; subst hw
      decide)
    (fun _ _ h => pipeReg_preserves_edscr_low r h) hb

theorem cycleSysBaseline_fetchAddr {r₀ r : Regs} (hb : CycleSysBaseline r₀ r) :
    CycleSysBaseline r₀ (fetchAddrSet r) :=
  cycleSysBaseline_of_frames fetchAddr_frames
    (fun w hw => by
      simp only [cycleFrameWrites, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hw))))
    (fun _ _ _ => rfl) hb

theorem cycleSysBaseline_midRest {r₀ r : Regs} (w : BitVec 32) (hb : CycleSysBaseline r₀ r) :
    CycleSysBaseline r₀ (midRest w r) :=
  cycleSysBaseline_of_frames (midRest_frames w)
    (fun v hv => by
      simp only [cycleFrameWrites, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hv))))
    (fun _ _ _ => rfl) hb

theorem cycleSysBaseline_condSet {r₀ r : Regs} (c : BitVec 4) (hb : CycleSysBaseline r₀ r) :
    CycleSysBaseline r₀ (condSet c r) :=
  cycleSysBaseline_of_frames (cond_frames c)
    (fun v hv => by
      simp only [cycleFrameWrites, List.mem_append]; exact Or.inl (Or.inl (Or.inr hv)))
    (fun _ _ _ => rfl) hb

theorem cycleSysBaseline_see {r₀ r : Regs} (see : Int) (hb : CycleSysBaseline r₀ r) :
    CycleSysBaseline r₀ (Register.SEE.set see r) :=
  cycleSysBaseline_of_frames (Forms.Impl.BtiStep.see_frames see)
    (fun v hv => by
      simp only [Forms.Impl.BtiStep.seeFootprint, List.mem_singleton] at hv; subst hv
      decide)
    (fun _ _ _ => rfl) hb

theorem cycleSysBaseline_writeX64 {r₀ r : Regs} (Rt : BitVec 5) (v : BitVec 64)
    (hb : CycleSysBaseline r₀ r) :
    CycleSysBaseline r₀ (Forms.AddSubShift.writeX64 Rt v r) := by
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  refine ⟨fun l hdisj hgpr hnz hzv hp => ?_, fun lo w hle => ?_⟩
  · have h1 := hb.1 l hdisj hgpr hnz hzv hp
    have h2 : l.copy r (Forms.AddSubShift.writeX64 Rt v r) = Forms.AddSubShift.writeX64 Rt v r :=
      hA.agree_of_frames (Forms.Impl.LdstKit.x_frames Rt v)
        (fun w hw => Forms.TwoRun.xFp_misses hgpr w hw) r l (List.mem_singleton_self l)
    exact hA.agree_trans (fun x hx => by simp at hx; subst hx; exact h1)
      (fun x hx => by simp at hx; subst hx; exact h2) l (List.mem_singleton_self l)
  · unfold Forms.AddSubShift.writeX64; split <;> exact hb.2 lo w hle

end IsaWitness.Release.TwoRun
