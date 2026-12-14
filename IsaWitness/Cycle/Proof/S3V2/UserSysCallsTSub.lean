/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.UserSysCallsT
public import IsaWitness.Cycle.Proof.S3V2.DcVaLeaves
public import IsaWitness.ModelIface.Step.Interface.S3UserSysCallsTSub
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps

@[expose] public noncomputable section
/-!
# S3 V2 `UserSysCallsTSubDispatchers` (D1059)

Constructs `UserSysCallsT.UserSysCallsTSubDispatchers` from
`Step.S3UserSysCallsTSub.Facts`, `Step.S3SysCallsSub.Facts`, `Step.S3SyncEnd.Facts`,
and `Arch.S3El3Traps.Facts` (C9-clean in `Cycle`).
-/
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.UserSysCallsTSub
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3SysCallsSub
open IsaWitness.ModelIface.Step.S3TimedWait
open IsaWitness.ModelIface.Step.S3UserSysCallsTSub
open IsaWitness.Cycle.Proof.S3V2.UserSysCallsT
open IsaWitness.Cycle.Proof.S3V2.DcVaLeaves

private theorem stepOK_to_runOK2 {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : StepOK Is Iw E r) : RunOK2 Is Iw E r := by
  cases r with
  | ok a t => exact h
  | error e t =>
    cases e with
    | User u =>
      obtain ⟨hAllow, hPost⟩ := h
      exact ⟨by simpa [AllowedExc] using hAllow, hPost⟩
    | _ => exact h.elim

private theorem runOK2_to_stepOK {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 Is Iw E r) : StepOK Is Iw E r := by
  cases r with
  | ok a t => exact h
  | error e t =>
    cases e with
    | User u =>
      obtain ⟨hAllow, hPost⟩ := h
      exact ⟨by simpa [AllowedExc] using hAllow, hPost⟩
    | _ => exact h.elim

private theorem el2At_eq {W : Footprint} {sX v : State} (hv : ExecInvW W sX v) :
    SimdAccess.el2At v.regs = SimdAccess.el2At sX.regs := by
  have hA := hv.1.2
  have hF : sX.regs.FeatureImpl = v.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (hA (.field .FeatureImpl) (by unfold Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  have hS : sX.regs.bank_BitVec_64 .SCR_EL3 = v.regs.bank_BitVec_64 .SCR_EL3 := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
      (hA (.bBitVec_64 .SCR_EL3) (by unfold Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
    SimdAccess.secureEL2 SimdAccess.secureEL2Allowed featureAt
  simp only [hF, Register.SCR_EL3, Regs.ref_BitVec_64, hS]

private theorem edscr12 [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts] :
    EdscrPreserved12 :=
  fun el rec ret off s t hel hCtx hQuiet hBrbe hTake =>
    hEl3.takeException_preserves_edscr el rec ret off s t
      (hel.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) hCtx hQuiet hBrbe hTake

private theorem trap024OK_of_facts [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [hSC : IsaWitness.ModelIface.Step.S3SysCallsSub.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) :
    Trap024OK W sX (CallTaken W sX) := by
  intro v target ec hv hec hT
  obtain ⟨final, mid, rec, hrun, hNoFarB, hEL, hmr, hmm, hmt, hRec, hEdF⟩ :=
    hSC.sysTrap024_receipt edscr12 hv target ec hec hT
  have hel : target = 1#2 ∨ target = 2#2 := hT.elim Or.inl (fun h2 => Or.inr h2.1)
  have hEl2 : target = EL2 → SimdAccess.el2At v.regs = true := by
    intro h2
    rcases hT with h1 | ⟨_, he2⟩
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact (el2At_eq hv).trans he2
  have hNoFar : reportsFar rec.exceptype = true →
      final.regs.bank_BitVec_64 (Cycle.farOf target) = rec.vaddress := by
    rw [hNoFarB]; intro h; cases h
  exact ⟨final, hrun, Or.inl (excTakenDone_of_receipt12 hFp ha64 hv rfl rfl hv.1.1.2.2.2.2.2
    hmr hmm hmt hel hEL hEl2 hNoFar hRec hEdF)⟩

private theorem trap07OK_of_facts [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [hSC : IsaWitness.ModelIface.Step.S3SysCallsSub.Facts]
    [hU : IsaWitness.ModelIface.Step.S3UserSysCallsTSub.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) :
    Trap07OK W sX (CallTaken W sX) := by
  intro v target ec hv hec hT
  rcases hec with rfl | rfl
  · exact trap024OK_of_facts hFp ha64 v target 0 hv (Or.inl rfl) hT
  · obtain ⟨final, mid, rec, hrun, hNoFarB, hEL, hmr, hmm, hmt, hRec, hEdF⟩ :=
      hU.sysTrap7_receipt edscr12 hv target hT
    have hel : target = 1#2 ∨ target = 2#2 := hT.elim Or.inl (fun h2 => Or.inr h2.1)
    have hEl2 : target = EL2 → SimdAccess.el2At v.regs = true := by
      intro h2
      rcases hT with h1 | ⟨_, he2⟩
      · exact absurd (h1.symm.trans h2) (by decide)
      · exact (el2At_eq hv).trans he2
    have hNoFar : reportsFar rec.exceptype = true →
        final.regs.bank_BitVec_64 (Cycle.farOf target) = rec.vaddress := by
      rw [hNoFarB]; intro h; cases h
    exact ⟨final, hrun, Or.inl (excTakenDone_of_receipt12 hFp ha64 hv rfl rfl hv.1.1.2.2.2.2.2
      hmr hmm hmt hel hEL hEl2 hNoFar hRec hEdF)⟩

private theorem fpEl3OK_of_el3Traps [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    {W : Footprint} {sX : State} (hT : EL3TrapsAt W sX) :
    FpEl3OK W sX (CallTaken W sX) := by
  intro v hv h3 hTfp
  have hFp3 : SysTable.fpTrap3 v.regs = true := by
    unfold SysTable.fpTrap3 SimdAccess.hasEL3
    have h3' : featureAt v.regs .FEAT_AA64EL3 = true := by
      have hNo32 := hv.1.1.1.1.user.noAArch32Above.2.2
      unfold Regime.haveEL at h3
      simpa [EL0, EL1, EL2, EL3, hNo32] using h3
    simp only [h3', hTfp, beq_self_eq_true, Bool.and_self]
  have hR := hT v (.systemAccessTrap 3#2 7) hv (Or.inr ⟨rfl, rfl, hFp3⟩)
  change RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_SystemAccessTrap 3#2 7 v)
    at hR
  have hNoTme : featureAt v.regs .FEAT_TME = false := hv.1.1.2.1.1.2.1
  have hNoRme : featureAt v.regs .FEAT_RME = false := hv.1.1.2.1.1.1.2.2.2.2.1
  have hNotT16 : v.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [hv.1.1.2.1.2]; intro h; cases h
  obtain ⟨_, _, _, final, hTaken, _, _, _⟩ :=
    hEl3.el3_systemAccessTrap7_taken v hv.1.1.1.1.user hv.1.1.1.1.off hv.1.1.2.1.1.1
      hNoTme hNoRme hNotT16 h3
  rw [hTaken] at hR
  exact ⟨final, hTaken, Or.inl (by simpa [IsExceptionTaken] using hR.2)⟩

private theorem wfxEl3Callback_of_el3Traps {W : Footprint} {sX : State} (hT : EL3TrapsAt W sX) :
    WfxEl3Callback W sX (ExecW sX) (CallTaken W sX) := by
  intro before rec hIb hKind h3 hTwx hNoPa
  have hKindLive : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact Or.inl (by simp [EntryReportKind])
  have hNoFar : Exception.reportsFar rec.exceptype = false := by rw [hKind]; rfl
  have hNoFarC : (ExceptionClass.ofException rec.exceptype).writesFar = false := by
    rw [hKind]; rfl
  have hR := hT before (.takeException EL3 rec before.regs._PC 0) hIb
    (Or.inr ⟨rfl, Or.inl ⟨hKind, h3, hTwx⟩, Or.inl hKindLive, hNoPa, hNoFar, hNoFarC⟩)
  change RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_TakeException 3#2 rec before.regs._PC 0 before) at hR
  have hR' : RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      (AArch64_TakeException 3#2 rec before.regs._PC 0 before) := by
    cases hRun : AArch64_TakeException 3#2 rec before.regs._PC 0 before with
    | ok a t => rw [hRun] at hR; exact hR
    | error e t =>
      rw [hRun] at hR
      cases e with
      | User u' =>
        obtain ⟨hA, hP⟩ := hR
        refine ⟨hA, ?_⟩
        by_cases hIs : IsExceptionTaken u' = true <;> simp only [hIs, ↓reduceIte] at hP ⊢
        · exact Or.inl hP
        · exact hP
      | _ => exact hR.elim
  exact runOK2_to_stepOK hR'

/-- D1059: constructs `UserSysCallsT.UserSysCallsTSubDispatchers` (5/5 fields). -/
theorem userSysCallsTSubDispatchers
    [hU : IsaWitness.ModelIface.Step.S3UserSysCallsTSub.Facts]
    [hSC : IsaWitness.ModelIface.Step.S3SysCallsSub.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts] :
    UserSysCallsT.UserSysCallsTSubDispatchers where
  read := fun hW ha64 hT hI r t =>
    stepOK_to_runOK2 (hU.userSysRead_step
      (trap024OK_of_facts hW ha64) (trap07OK_of_facts hW ha64) (fpEl3OK_of_el3Traps hT) hI r t)
  write := fun hW ha64 hT hI r hw t =>
    stepOK_to_runOK2 (hU.userSysWrite_step
      (trap024OK_of_facts hW ha64) (trap07OK_of_facts hW ha64) (fpEl3OK_of_el3Traps hT) hI r hw t)
  hint_simple := fun h h1 h2 h3 h4 h5 hI =>
    stepOK_to_runOK2 (hU.hint_simple_step h h1 h2 h3 h4 h5 hI)
  hint_wfe := fun hW hWd ha64 hT hI =>
    stepOK_to_runOK2 (hU.hint_wfe_step edscr12 hWd hI
      (fun t ht => Or.inr ⟨ht, ht.1.1.1.1.user.el0⟩)
      (fun hIv hKind hmr hmm hmt hel hEL hEl2 hRec hEdscr =>
        Or.inl (excTakenDone_of_receipt12 hW ha64 hIv rfl rfl hIv.1.1.2.2.2.2.2
          hmr hmm hmt hel hEL hEl2 (fun h => by rw [hKind] at h; cases h) hRec hEdscr))
      (wfxEl3Callback_of_el3Traps hT))
  hint_wfi := fun hW hWd ha64 hT hI =>
    stepOK_to_runOK2 (hU.hint_wfi_step edscr12 hWd hI
      (fun t ht => Or.inr ⟨ht, ht.1.1.1.1.user.el0⟩)
      (fun hIv hKind hmr hmm hmt hel hEL hEl2 hRec hEdscr =>
        Or.inl (excTakenDone_of_receipt12 hW ha64 hIv rfl rfl hIv.1.1.2.2.2.2.2
          hmr hmm hmt hel hEL hEl2 (fun h => by rw [hKind] at h; cases h) hRec hEdscr))
      (wfxEl3Callback_of_el3Traps hT))

end IsaWitness.Cycle.Proof.S3V2.UserSysCallsTSub
