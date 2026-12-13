/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs

/-!
# S3 V2 quick-closer slice (D899)

Discharges four `S3V2Top` OPEN fields directly from `Cycle.Proof.S3V2.Defs` with zero extra
hypotheses and zero `ArmFull` unfolding (C9):
* `S3V2Top.Leaves.debugCalls_gap`
* `S3V2Top.Leaves.esbFacts_of_runR`
* `S3V2Top.Facts.failDsbTransaction_gap`
* `S3V2Top.Facts.sysCallsT_of_writePState`
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.StageBQuick
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

/-! ### 1. `debugCalls_gap` (`S3V2Top.Leaves`) -/

private theorem edscr_of_noHalt {s : State} (h : Debug.NoHaltConfig s) :
    _get_EDSCR_Type_HDE (Exception.edscrB s.regs) = 0#1 ∧
      (_get_EDSCR_Type_STATUS (Exception.edscrB s.regs) = 1#6 ∨
        _get_EDSCR_Type_STATUS (Exception.edscrB s.regs) = 2#6) := by
  obtain ⟨w, ans, hde, -, st⟩ := h.edscr
  obtain ⟨u, before, _⟩ := ans s ⟨rfl, rfl, rfl, rfl⟩
  have hr : EDSCR_read () s = .ok (Exception.edscrB s.regs) s := rfl
  rw [hr] at before
  have e := (EStateM.Result.ok.inj before).1
  subst e
  exact ⟨hde, st⟩

private theorem haltedAt_false_of_stepReady {s : State} (h : StepReady s) :
    haltedAt s.regs = false := by
  have st := (edscr_of_noHalt h.off.noHalt).2
  have eq : haltedAt s.regs =
      !(_get_EDSCR_Type_STATUS (Exception.edscrB s.regs) == 0b000001#6 ||
        _get_EDSCR_Type_STATUS (Exception.edscrB s.regs) == 0b000010#6) := rfl
  rw [eq]
  rcases st with st | st <;> rw [st] <;> decide

private theorem callHde_false_of_stepReady {s : State} (h : StepReady s) :
    callHde s.regs = false := by
  have hde := (edscr_of_noHalt h.off.noHalt).1
  have eq : callHde s.regs = (_get_EDSCR_Type_HDE (Exception.edscrB s.regs) != 0#1) := rfl
  rw [eq, hde]
  decide

/-- D899: discharges `S3V2Top.Leaves.debugCalls_gap`. -/
theorem debugCalls_gap_proved : S3V2F.debugCalls_gap := by
  intro W sX u op _ _ _ hI hq
  have hst : StepReady u := ((cycleExecReady_iff u).1 hI.1.1.1).1
  cases op with
  | changeState t =>
    have h : haltedAt u.regs = true := hq
    rw [haltedAt_false_of_stepReady hst] at h; cases h
  | haltInstruction =>
    have h : callHde u.regs = true := hq
    rw [callHde_false_of_stepReady hst] at h; cases h

/-! ### 2. `esbFacts_of_runR` (`S3V2Top.Leaves`) -/

private theorem copy_keeps_pstateA (l : Loc)
    (hl : UserView.LocAlg.overlap (.pstate .A) l = false) (s t : Regs) :
    (l.copy s t).PSTATE.A = t.PSTATE.A := by
  cases l with
  | pstate f =>
    cases f <;> first | rfl | (simp [UserView.LocAlg.overlap] at hl)
  | field f =>
    cases f <;> first | rfl | (simp [UserView.LocAlg.overlap] at hl)
  | _ => rfl

private theorem copy_keeps_feat (l : Loc)
    (hl : UserView.LocAlg.overlap (.field .FeatureImpl) l = false) (s t : Regs) :
    (l.copy s t).FeatureImpl = t.FeatureImpl := by
  cases l with
  | field f =>
    cases f <;> first | rfl | (simp [UserView.LocAlg.overlap] at hl)
  | _ => rfl

private theorem restore_keeps_pstateA (fp : Footprint)
    (h : ∀ l ∈ fp, UserView.LocAlg.overlap (.pstate .A) l = false) (s t : Regs) :
    (Footprint.restore fp s t).PSTATE.A = t.PSTATE.A := by
  induction fp generalizing t with
  | nil => rfl
  | cons l ls ih =>
    change (Footprint.restore ls s (l.copy s t)).PSTATE.A = t.PSTATE.A
    rw [ih (fun l_mem hm => h l_mem (List.mem_cons_of_mem _ hm))]
    exact copy_keeps_pstateA l (h l List.mem_cons_self) s t

private theorem restore_keeps_feat (fp : Footprint)
    (h : ∀ l ∈ fp, UserView.LocAlg.overlap (.field .FeatureImpl) l = false) (s t : Regs) :
    (Footprint.restore fp s t).FeatureImpl = t.FeatureImpl := by
  induction fp generalizing t with
  | nil => rfl
  | cons l ls ih =>
    change (Footprint.restore ls s (l.copy s t)).FeatureImpl = t.FeatureImpl
    rw [ih (fun l_mem hm => h l_mem (List.mem_cons_of_mem _ hm))]
    exact copy_keeps_feat l (h l List.mem_cons_self) s t

private theorem restore_keeps_b64 (k : Bank_BitVec_64) (fp : Footprint)
    (h : ∀ l ∈ fp, UserView.LocAlg.overlap (.bBitVec_64 k) l = false) (s t : Regs) :
    (Footprint.restore fp s t).bank_BitVec_64 k = t.bank_BitVec_64 k := by
  induction fp generalizing t with
  | nil => rfl
  | cons l ls ih =>
    change (Footprint.restore ls s (l.copy s t)).bank_BitVec_64 k = t.bank_BitVec_64 k
    rw [ih (fun l_mem hm => h l_mem (List.mem_cons_of_mem _ hm))]
    cases l with
    | bBitVec_64 k_other =>
      have hl := h (.bBitVec_64 k_other) List.mem_cons_self
      have hne : k ≠ k_other := by
        intro heq; subst heq; simp [UserView.LocAlg.overlap] at hl
      simp [Loc.copy, RegMap.set, hne]
    | field f => cases f <;> rfl
    | _ => rfl

private theorem restore_keeps_b32 (k : Bank_BitVec_32) (fp : Footprint)
    (h : ∀ l ∈ fp, UserView.LocAlg.overlap (.bBitVec_32 k) l = false) (s t : Regs) :
    (Footprint.restore fp s t).bank_BitVec_32 k = t.bank_BitVec_32 k := by
  induction fp generalizing t with
  | nil => rfl
  | cons l ls ih =>
    change (Footprint.restore ls s (l.copy s t)).bank_BitVec_32 k = t.bank_BitVec_32 k
    rw [ih (fun l_mem hm => h l_mem (List.mem_cons_of_mem _ hm))]
    cases l with
    | bBitVec_32 k_other =>
      have hl := h (.bBitVec_32 k_other) List.mem_cons_self
      have hne : k ≠ k_other := by
        intro heq; subst heq; simp [UserView.LocAlg.overlap] at hl
      simp [Loc.copy, RegMap.set, hne]
    | field f => cases f <;> rfl
    | _ => rfl

/-- D899: discharges `S3V2Top.Leaves.esbFacts_of_runR`. -/
theorem esbFacts_of_runR_proved : S3V2F.esbFacts_of_runR := by
  intro W sX u op hI h hop
  subst hop
  rcases h with h | ⟨hF, hA, hFI, hS, hH, hE⟩
  · exact (h : False).elim
  · have hr : Footprint.restore W sX.regs u.regs = sX.regs := hI.2
    have eqA : u.regs.PSTATE.A = sX.regs.PSTATE.A :=
      (restore_keeps_pstateA W hA sX.regs u.regs).symm.trans (congrArg (fun r => r.PSTATE.A) hr)
    have eqFI : u.regs.FeatureImpl = sX.regs.FeatureImpl :=
      (restore_keeps_feat W hFI sX.regs u.regs).symm.trans (congrArg Regs.FeatureImpl hr)
    have eqS : u.regs.bank_BitVec_64 .SCR_EL3 = sX.regs.bank_BitVec_64 .SCR_EL3 :=
      (restore_keeps_b64 .SCR_EL3 W hS sX.regs u.regs).symm.trans
        (congrArg (fun r => r.bank_BitVec_64 .SCR_EL3) hr)
    have eqH : u.regs.bank_BitVec_64 .HCR_EL2 = sX.regs.bank_BitVec_64 .HCR_EL2 :=
      (restore_keeps_b64 .HCR_EL2 W hH sX.regs u.regs).symm.trans
        (congrArg (fun r => r.bank_BitVec_64 .HCR_EL2) hr)
    have eqE : u.regs.bank_BitVec_32 ._EDSCR = sX.regs.bank_BitVec_32 ._EDSCR :=
      (restore_keeps_b32 ._EDSCR W hE sX.regs u.regs).symm.trans
        (congrArg (fun r => r.bank_BitVec_32 ._EDSCR) hr)
    have eqEl2 : SimdAccess.el2At u.regs = SimdAccess.el2At sX.regs := by
      unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
        SimdAccess.secureEL2 SimdAccess.secureEL2Allowed featureAt
      simp only [Register.SCR_EL3, Regs.ref_BitVec_64, eqFI, eqS]
    refine ⟨?_, ?_, ?_⟩
    · change u.regs.PSTATE.A = 0#1; rw [eqA]; exact hF.1
    · change (SimdAccess.el2At u.regs &&
        _get_HCR_EL2_Type_TGE (u.regs.bank_BitVec_64 .HCR_EL2) == 0#1 &&
        _get_HCR_EL2_Type_AMO (u.regs.bank_BitVec_64 .HCR_EL2) == 1#1 &&
        _get_HCR_EL2_Type_VSE (u.regs.bank_BitVec_64 .HCR_EL2) == 1#1) = false
      rw [eqEl2, eqH]; exact hF.2.1
    · change _get_EDSCR_Type_INTdis (u.regs.bank_BitVec_32 ._EDSCR) = 0#2
      rw [eqE]; exact hF.2.2

/-! ### 3. `failDsbTransaction_gap` (`S3V2Top.Facts`) -/

/-- D899: discharges `S3V2Top.Facts.failDsbTransaction_gap`. -/
theorem failDsbTransaction_gap_proved {canon : InventoryWitnesses} :
    S3V2F.failDsbTransaction_gap canon := by
  intro W sX u _ hI hQ
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hQ0 : callInTransaction u.regs = true := hQ
  simp [callInTransaction, hNoTme] at hQ0

/-! ### 4. `sysCallsT_of_writePState` (`S3V2Top.Facts`) -/

private theorem runOK2_mono_exc_aux {α : Type} {P Q E1 E2 : State → Prop}
    (hE : ∀ s, E1 s → E2 s) {r : EStateM.Result (Error exception) State α}
    (h : RunOK2 P Q E1 r) : RunOK2 P Q E2 r := by
  cases r with
  | ok _ _ => exact h
  | error e s =>
    cases e with
    | User _ =>
      obtain ⟨h1, h2⟩ := h
      refine ⟨h1, ?_⟩
      split
      · rename_i ht; simp only [ht, ↓reduceIte] at h2; exact hE s h2
      · rename_i ht; simp only [ht] at h2; exact h2
    | _ => exact h

/-- D899: discharges `S3V2Top.Facts.sysCallsT_of_writePState`. -/
theorem sysCallsT_of_writePState_proved {canon : InventoryWitnesses} :
    S3V2F.sysCallsT_of_writePState canon := by
  intro hPS W sX u field operand _ hI hQ
  exact runOK2_mono_exc_aux (fun _ h => Or.inl h) (hPS field operand hI hQ)

end IsaWitness.Cycle.Proof.S3V2.StageBQuick
