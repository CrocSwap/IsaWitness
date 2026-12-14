/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs

/-!
# S3 V2 `cfgScope_of_gap` and `sysRegCallsT357_of_closedPt` (D899)

Discharges two `S3V2Top.Facts` OPEN fields with zero extra hypotheses and zero `ArmFull`
unfolding (C9):
* `S3V2Top.Facts.cfgScope_of_gap`
* `S3V2Top.Facts.sysRegCallsT357_of_closedPt`
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.StageBCfg357
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

private theorem gapCtx_not_mem {canon : InventoryWitnesses} {W : Footprint} {sX : State}
    (h : GapCtx canon W sX) (l : Loc)
    (hd : l ∉ takenLocs) (hS : l ≠ .bInt .SEE) (hc : ∀ k, l ∉ callKindWrites k) : l ∉ W := by
  obtain ⟨ws, cs, rfl, hws⟩ := h.foot
  intro hl
  unfold execWritesFp at hl
  rcases List.mem_insert_iff.1 hl with h1 | h1
  · exact hS h1
  rcases List.mem_append.1 h1 with h2 | h2
  · exact hd (hws l h2)
  · unfold callWrites at h2
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 h2)
    exact hc k hk

private theorem restore_b64_not_mem (k : Bank_BitVec_64) (fp : Footprint)
    (hnot : Loc.bBitVec_64 k ∉ fp) (s t : Regs) :
    (Footprint.restore fp s t).bank_BitVec_64 k = t.bank_BitVec_64 k := by
  induction fp generalizing t with
  | nil => rfl
  | cons l ls ih =>
    have h1 : l ≠ Loc.bBitVec_64 k := fun h => hnot (h ▸ List.mem_cons_self)
    have h2 : Loc.bBitVec_64 k ∉ ls := fun h => hnot (List.mem_cons_of_mem _ h)
    change (Footprint.restore ls s (l.copy s t)).bank_BitVec_64 k = t.bank_BitVec_64 k
    rw [ih h2]
    cases l with
    | bBitVec_64 k_other =>
      have hne : k ≠ k_other := fun heq => h1 (by subst heq; rfl)
      simp [Loc.copy, RegMap.set, hne]
    | field f => cases f <;> rfl
    | _ => rfl

private theorem restore_feat_not_mem (fp : Footprint)
    (hnot : Loc.field .FeatureImpl ∉ fp) (s t : Regs) :
    (Footprint.restore fp s t).FeatureImpl = t.FeatureImpl := by
  induction fp generalizing t with
  | nil => rfl
  | cons l ls ih =>
    have h1 : l ≠ Loc.field .FeatureImpl := fun h => hnot (h ▸ List.mem_cons_self)
    have h2 : Loc.field .FeatureImpl ∉ ls := fun h => hnot (List.mem_cons_of_mem _ h)
    change (Footprint.restore ls s (l.copy s t)).FeatureImpl = t.FeatureImpl
    rw [ih h2]
    cases l with
    | field f => cases f <;> first | rfl | exact absurd rfl h1
    | _ => rfl

private theorem execInvW_b64 {W : Footprint} {sX u : State} (hI : ExecInvW W sX u)
    (k : Bank_BitVec_64) (hnot : Loc.bBitVec_64 k ∉ W) :
    u.regs.bank_BitVec_64 k = sX.regs.bank_BitVec_64 k :=
  (restore_b64_not_mem k W hnot sX.regs u.regs).symm.trans
    (congrArg (fun r => r.bank_BitVec_64 k) hI.2)

private theorem execInvW_feat {W : Footprint} {sX u : State} (hI : ExecInvW W sX u)
    (hnot : Loc.field .FeatureImpl ∉ W) (f : Feature) :
    featureAt u.regs f = featureAt sX.regs f := by
  have heq : u.regs.FeatureImpl = sX.regs.FeatureImpl :=
    (restore_feat_not_mem W hnot sX.regs u.regs).symm.trans (congrArg Regs.FeatureImpl hI.2)
  unfold featureAt
  rw [heq]

private theorem mdscr_not_mem {canon : InventoryWitnesses} {W : Footprint} {sX : State}
    (hC : GapCtx canon W sX) : Loc.bBitVec_64 .MDSCR_EL1 ∉ W :=
  gapCtx_not_mem hC _ (by decide) (by decide)
    (fun k => by cases k <;> simp [callKindWrites, CycleAmbient])

private theorem pmu_not_mem {canon : InventoryWitnesses} {W : Footprint} {sX : State}
    (hC : GapCtx canon W sX) : Loc.bBitVec_64 .PMUSERENR_EL0 ∉ W :=
  gapCtx_not_mem hC _ (by decide) (by decide)
    (fun k => by cases k <;> simp [callKindWrites, CycleAmbient])

private theorem feat_not_mem {canon : InventoryWitnesses} {W : Footprint} {sX : State}
    (hC : GapCtx canon W sX) : Loc.field .FeatureImpl ∉ W :=
  gapCtx_not_mem hC _ (by decide) (by decide)
    (fun k => by cases k <;> simp [callKindWrites, CycleAmbient])

/-! ### 1. `cfgScope_of_gap` (`S3V2Top.Facts`) -/

/-- D899: discharges `S3V2Top.Facts.cfgScope_of_gap`. -/
theorem cfgScope_of_gap_proved {canon : InventoryWitnesses} :
    S3V2F.cfgScope_of_gap canon := by
  intro W sX u hC hI ⟨h1, h2, h3, h4, h5⟩
  have em := execInvW_b64 hI .MDSCR_EL1 (mdscr_not_mem hC)
  have ep := execInvW_b64 hI .PMUSERENR_EL0 (pmu_not_mem hC)
  have hf := execInvW_feat hI (feat_not_mem hC)
  refine ⟨?_, ?_, (hf _).trans h3, (hf _).trans h4, ?_⟩
  · simp only [enSpmAtom, Atom.holds] at h1 ⊢; rw [em]; exact h1
  · simp only [pmuSwAtom, Atom.holds] at h2 ⊢; rw [ep]; exact h2
  · simp only [tdccAtom, Atom.holds] at h5 ⊢; rw [em]; exact h5

/-! ### 2. `sysRegCallsT357_of_closedPt` (`S3V2Top.Facts`) -/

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

private theorem spmOffAt_of_call {canon : InventoryWitnesses} {W : Footprint} {sX u0 : State}
    (hC : GapCtx canon W sX) (hI : ExecInvW W sX u0) (h : enSpmAtom.holds u0.regs = true) :
    SysGen.SpmOffAt W sX := fun u hu => by
  have hb := mdscr_not_mem hC
  have e0 : (u0.regs.bank_BitVec_64 .MDSCR_EL1).extractLsb' 34 1 = 0#1 := by
    simpa [enSpmAtom, Atom.holds] using h
  have h1 := execInvW_b64 hI .MDSCR_EL1 hb
  have h2 := execInvW_b64 hu .MDSCR_EL1 hb
  change (u.regs.bank_BitVec_64 .MDSCR_EL1).extractLsb' 34 1 = 0#1
  rw [h2, ← h1]
  exact e0

private theorem pmuSwOffAt_of_call {canon : InventoryWitnesses} {W : Footprint} {sX u0 : State}
    (hC : GapCtx canon W sX) (hI : ExecInvW W sX u0) (h : pmuSwAtom.holds u0.regs = true) :
    PmuSwOffAt W sX := fun u hu => by
  have hb := pmu_not_mem hC
  have e0 : (u0.regs.bank_BitVec_64 .PMUSERENR_EL0).extractLsb' 1 1 = 0#1 := by
    simpa [pmuSwAtom, Atom.holds] using h
  have h1 := execInvW_b64 hI .PMUSERENR_EL0 hb
  have h2 := execInvW_b64 hu .PMUSERENR_EL0 hb
  change (u.regs.bank_BitVec_64 .PMUSERENR_EL0).extractLsb' 1 1 = 0#1
  rw [h2, ← h1]
  exact e0

private theorem mdscrAtom_atSX {canon : InventoryWitnesses} {W : Footprint} {sX u0 : State}
    (hC : GapCtx canon W sX) (hI : ExecInvW W sX u0) (h : tdccAtom.holds u0.regs = true) :
    tdccAtom.holds sX.regs = true := by
  have h1 := execInvW_b64 hI .MDSCR_EL1 (mdscr_not_mem hC)
  simp only [tdccAtom, Atom.holds] at h ⊢
  rw [← h1]
  exact h

private def SysRegTScope : SysOp → Prop
  | .read _ _ _ _ _ t => 0 ≤ t ∧ t ≤ 31
  | .write _ _ _ _ _ t => 0 ≤ t ∧ t ≤ 31
  | _ => True

private theorem sysRegTScope_of_partTakenQ {u : State} (op : SysOp)
    (hQ : PartTakenQ u (.sys op)) : SysRegTScope op := by
  cases op <;> first | exact trivial | exact hQ

private theorem sysRegCallsT_gap357 {W : Footprint} {sX u : State} (op : SysOp)
    (hT : PartTakenTerm (Call.sys op)) (hne : ∀ f o, op ≠ .writePState f o)
    (hI : ExecInvW W sX u) (hDisp : SysRegDispatchOK357 W sX) (ht : SysRegTScope op)
    (hs : SysRWScopeV2 op) (hp : PmxevReadScope op) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u) := by
  cases op with
  | read op0 op1 crn crm op2 t =>
    exact runOK2_mono_exc_aux (E2 := CallTaken W sX) (fun _ h => Or.inl h)
      (hDisp.1 op0 op1 crn crm op2 t ht hs.1 hs.2 hp u hI)
  | write op0 op1 crn crm op2 t =>
    exact runOK2_mono_exc_aux (E2 := CallTaken W sX) (fun _ h => Or.inl h)
      (hDisp.2 op0 op1 crn crm op2 t ht hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 u hI)
  | writePState f o => exact absurd rfl (hne f o)
  | _ => exact absurd hT (by unfold PartTakenTerm; exact id)

/-- D899: discharges `S3V2Top.Facts.sysRegCallsT357_of_closedPt`. -/
theorem sysRegCallsT357_of_closedPt_proved {canon : InventoryWitnesses} :
    S3V2F.sysRegCallsT357_of_closedPt canon := by
  intro closed W sX u op hC hT hne hW hD ha64 _ _ _ hI hQ
  have hx : SysRWImpScope op ∧ CfgScope u := hQ.2.1.2
  obtain ⟨hsc, hspm, hpmu, hpie, hpoe, htdcc⟩ := hx
  have hf := execInvW_feat hI (feat_not_mem hC)
  exact sysRegCallsT_gap357 op hT hne hI
    (closed hC hW hD ha64 (spmOffAt_of_call hC hI hspm) (pmuSwOffAt_of_call hC hI hpmu)
      ((hf _).symm.trans hpie) ((hf _).symm.trans hpoe) (mdscrAtom_atSX hC hI htdcc))
    (sysRegTScope_of_partTakenQ op hQ.1) hsc hQ.2.2

end IsaWitness.Cycle.Proof.S3V2.StageBCfg357
