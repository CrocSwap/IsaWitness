/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.DcVaLeaves
public import IsaWitness.Cycle.Interface.S6
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps
public import IsaWitness.ModelIface.Arch.Interface.S3ReachEsb
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Step.Interface.S3Zva
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd

/-!
# S3 V2 `zva_sysLeafOK` (D899)

Discharges `S3V2Top.Facts.zva_sysLeafOK` from `ModelIface.Step.S3Zva.Facts`,
`ModelIface.Step.S3DcVa.Facts`, `ModelIface.Step.S3SyncEnd.Facts`,
`ModelIface.Arch.S3El3Traps.Facts`, `ModelIface.Arch.S3ReachEsb.Facts`,
`s6_exceptionEntry_stmt`, and `S3V2F.reachExec_execInv` with zero `ArmFull` unfolding (C9).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.ZvaLeaf
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3Zva
open IsaWitness.Cycle.Proof.S3V2.DcVaLeaves
open IsaWitness.Std.Kit.Core.ObservationFrame

private theorem stepOK_to_runOK2 {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : StepOK Is Iw E r) : RunOK2 Is Iw E r := by
  cases r with
  | ok a t => exact h
  | error e t => cases e <;> exact h

private theorem runOK2_to_stepOK {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 Is Iw E r) : StepOK Is Iw E r := by
  cases r with
  | ok a t => exact h
  | error e t => cases e <;> exact h

private theorem runOK2_weaken_taken_local {α : Type} {Is Iw E1 E2 : State → Prop}
    {r : EStateM.Result (Sail.Error exception) State α}
    (hE : ∀ t, E1 t → E2 t) (h : RunOK2 Is Iw E1 r) : RunOK2 Is Iw E2 r := by
  cases r with
  | ok _ _ => exact h
  | error e t =>
    cases e with
    | User eu =>
      unfold RunOK2 at h ⊢
      refine ⟨h.1, ?_⟩
      by_cases ht : IsExceptionTaken eu = true
      · simp only [ht, ↓reduceIte] at h ⊢; exact hE t h.2
      · simp only [ht] at h ⊢; exact h.2
    | _ => exact h

private theorem dczid_noOverlap_gapCtx {canon : InventoryWitnesses} {W : Footprint} {sX : State}
    (hC : GapCtx canon W sX) :
    ∀ l' ∈ W, UserView.LocAlg.overlap (.bBitVec_64 .DCZID_EL0) l' = false := by
  obtain ⟨ws, cs, rfl, hws⟩ := hC.foot
  intro l' hl'
  unfold execWritesFp at hl'
  rcases List.mem_insert_iff.1 hl' with rfl | h1
  · decide
  rcases List.mem_append.1 h1 with h2 | h2
  · have hm := hws l' h2
    have hall : ∀ k ∈ takenLocs, UserView.LocAlg.overlap (.bBitVec_64 .DCZID_EL0) k = false := by
      unfold takenLocs; decide
    exact hall l' hm
  · unfold callWrites at h2
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 h2)
    have hall : ∀ (k : CallKind),
        ∀ l ∈ callKindWrites k, UserView.LocAlg.overlap (.bBitVec_64 .DCZID_EL0) l = false := by
      intro ck
      cases ck with
      | defect _ => intro l hl; simp [callKindWrites] at hl
      | _ => unfold callKindWrites; decide
    exact hall k l' hk

private theorem zeroBlock_of_gapCtx [hRA : IsaWitness.ModelIface.Arch.S3ReachEsb.Facts]
    {canon : InventoryWitnesses} (hReachInv : S3V2F.reachExec_execInv canon)
    {W : Footprint} {sX : State} (hC : GapCtx canon W sX) {u : State} (hu : ExecInvW W sX u) :
    ZeroBlockWellFormed u.regs := by
  obtain ⟨inv, s, c, acc, sF, drawn, w, H, hReach⟩ := hC.reach
  have hFIx : sX.regs.FeatureImpl = s.regs.FeatureImpl := (hReachInv H hReach).2.2.2
  have hDczX : Register.DCZID_EL0.get sX.regs = Register.DCZID_EL0.get s.regs :=
    hRA.reachExec_dczid_eq
      ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above, H.ready.securityEncoding,
        H.ready.aa64el0, H.ready.census.pmuCounters⟩
      H.syncCfg.2.1 H.ready.cfg.cycleReady.2 H.hnoReset hReach
  have hFIu : u.regs.FeatureImpl = sX.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (hu.1.2 (.field .FeatureImpl) (by unfold Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this.symm
  have hd := dczid_noOverlap_gapCtx hC
  have hres : W.restore sX.regs u.regs = sX.regs := hu.2
  have hcomm := UserView.LocAlg.copy_restore_comm hd u.regs sX.regs u.regs
  rw [hres, UserView.LocAlg.copy_self] at hcomm
  have hDczU : Register.DCZID_EL0.get u.regs = Register.DCZID_EL0.get sX.regs := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .DCZID_EL0) (hcomm.trans hres)
    simpa [Loc.copy, Register.DCZID_EL0, Regs.ref_BitVec_64] using this
  have h0 : ZeroBlockWellFormed s.regs := H.ready.census.zeroBlock
  unfold ZeroBlockWellFormed featureAt at h0 ⊢
  rw [hDczU, hDczX, hFIu, hFIx]
  exact h0

/-- D899: discharges `S3V2Top.Facts.zva_sysLeafOK`. -/
theorem zva_sysLeafOK_proved [hDC : IsaWitness.ModelIface.Step.S3DcVa.Facts]
    [hZVA : IsaWitness.ModelIface.Step.S3Zva.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [hRA : IsaWitness.ModelIface.Arch.S3ReachEsb.Facts]
    (hS6 : s6_exceptionEntry_stmt)
    {canon : InventoryWitnesses} (hReachInv : S3V2F.reachExec_execInv canon) :
    DcVa.S3V2F.zva_sysLeafOK canon := by
  intro W sX hC hFp ha64 hT hS el op0 op1 crn op2 crm t ht u hI
  obtain ⟨inv, s, c, acc, sF, drawn, w, H, hReach⟩ := hC.reach
  have hRI := hReachInv H hReach
  have hB : Cycle.DataMemoryBacked sX := hRI.2.1
  have hNoMte2 : featureAt sX.regs .FEAT_MTE2 = false := by
    unfold featureAt; rw [hRI.2.2.2]; exact H.memCfg.noMTE2
  have hZB : ∀ v, ExecInvW W sX v → ZeroBlockWellFormed v.regs :=
    fun _ hv => zeroBlock_of_gapCtx hReachInv hC hv
  have hEd : EdscrPreserved12 := fun el' rec ret off s0 t' hel' hc hq hNoBrbe hrun =>
    hEl3.takeException_preserves_edscr el' rec ret off s0 t'
      (hel'.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) hc hq hNoBrbe hrun
  have hEl2Eq : ∀ v, ExecInvW W sX v → SimdAccess.el2At v.regs = SimdAccess.el2At sX.regs := by
    intro v hv
    have hA := hv.1.2
    have hF : sX.regs.FeatureImpl = v.regs.FeatureImpl := by
      have := congrArg (fun q : Regs => q.FeatureImpl)
        (hA (.field .FeatureImpl) (by unfold Iesb.entryReadLocs; decide))
      simpa [Loc.copy] using this
    have hSc : sX.regs.bank_BitVec_64 .SCR_EL3 = v.regs.bank_BitVec_64 .SCR_EL3 := by
      have := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
        (hA (.bBitVec_64 .SCR_EL3) (by unfold Iesb.entryReadLocs; decide))
      simpa [Loc.copy] using this
    unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
      SimdAccess.secureEL2 SimdAccess.secureEL2Allowed featureAt
    simp only [hF, Register.SCR_EL3, Regs.ref_BitVec_64, hSc]
  have hAbort : ∀ v va fault before, ExecInvW W sX v →
      TranslationFaultShape fault → (fault.access.acctype == .AccessType_IFETCH) = false →
      before.regs = v.regs → before.tags = v.tags → Cycle.TakenInv sX before →
      ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
        CallTaken W sX final := by
    intro v va fault before hv hShape hData hbr hbt hInvB
    obtain ⟨final, mid, el', rec, off, hrun, hel, hEl2, hEL, hmr, hmm, hmt, hRec, hFar, hEdF⟩ :=
      hDC.dataAbort_receipt hS6 hEd hv va fault hShape hData hbr hbt
    exact ⟨final, hrun, Or.inl (excTakenDone_of_receipt12 hFp ha64 hv hbr hbt hInvB hmr hmm hmt
      hel hEL hEl2 hFar hRec hEdF)⟩
  have hTrap : ∀ v target, ExecInvW W sX v →
      (target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) →
      ∃ final,
        AArch64_SystemAccessTrap target 24 v = .error (.User (.Error_ExceptionTaken ())) final ∧
        CallTaken W sX final := by
    intro v target hv hTg
    obtain ⟨final, mid, rec, hrun, htype, hEL, hmr, hmm, hmt, hRec, hEdF⟩ :=
      hDC.sysTrap24_receipt hEd hv target hTg
    have hel : target = 1#2 ∨ target = 2#2 := hTg.elim Or.inl (fun h2 => Or.inr h2.1)
    have hEl2 : target = EL2 → SimdAccess.el2At v.regs = true := by
      intro h2
      rcases hTg with h1 | ⟨_, he2⟩
      · exact absurd (h1.symm.trans h2) (by decide)
      · exact (hEl2Eq v hv).trans he2
    have hNoFar : reportsFar rec.exceptype = true →
        final.regs.bank_BitVec_64 (Cycle.farOf target) = rec.vaddress := by
      rw [htype]; intro h; cases h
    exact ⟨final, hrun, Or.inl (excTakenDone_of_receipt12 hFp ha64 hv rfl rfl hv.1.1.2.2.2.2.2
      hmr hmm hmt hel hEL hEl2 hNoFar hRec hEdF)⟩
  have hTr : DcZeroTrContract W sX (ExecW sX) (CallTaken W sX) :=
    fun acc' va sz v hv hdesc =>
      ⟨(hT acc' va sz v hv hdesc).1, fun e v' he =>
        runOK2_to_stepOK (runOK2_weaken_taken_local (fun _ => Or.inl)
          ((hT acc' va sz v hv hdesc).2 e v' he))⟩
  have hSf : ZvaStoreFrameS W sX := hS
  exact stepOK_to_runOK2 (hZVA.zva_leaf hB hNoMte2 hZB hAbort hTrap hTr hSf
    el op0 op1 crn op2 crm t ht u hI)

end IsaWitness.Cycle.Proof.S3V2.ZvaLeaf
