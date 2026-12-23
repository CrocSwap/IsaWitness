/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.EarlyEnd
public import IsaWitness.Cycle.Proof.S3V2.TakenInv
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.Receipt.Transport
import IsaWitness.Base.Tools.HostRegime

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false
set_option linter.unusedSectionVars false

private theorem edscrOk_of_kmc {r : Regs} (kernel : KernelMaintainedCfg r) :
    (Register._EDSCR.get r).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  rcases kernel.edscrNonDebug with h | h <;> simp only [Atom.holds, beq_iff_eq] at h
  · show (r.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h]; decide
  · show (r.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h]; decide

/-- D903: closes `S3V2Top.Leaves.undefined_entryV2` (v10 `S3UndefinedV2`). -/
theorem undefined_entryV2
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hU : IsaWitness.ModelIface.Step.S3Undef.Facts] :
    S3V2F.undefined_entryV2 := by
  intro s phase controls kernel enc w ex trapped
  have hA64 : UsingAArch32 () s = .ok false s :=
    hEod.usingAArch32_run s phase.1.user.aarch64 phase.1.user.aa64el0
  have hTrapped' : ((IsSEE ex || IsUNDEFINED ex) || IsUNPREDICTABLE ex) = true := by
    rw [Bool.or_assoc, trapped, Bool.or_true]
  have hHandler : execHandler enc w ex s = AArch64_UndefinedFault () s := by
    simp only [execHandler, hTrapped', ↓reduceIte, bind, EStateM.bind, hA64, Bool.false_eq_true]
  obtain ⟨el, rec, entry, t, hLv, hTy, hSame, hCtx, hQuiet, hTake, hRun, hEL, hRec, hSpe, hSS⟩ :=
    hU.undef_take s phase controls.1 controls.2.1
  have hRecS := hRT.receipt_transport_nil el rec s.regs._PC 0 hLv s entry t
    phase.1.user.aarch64 hSame.1 hSame.2.1 hSame.2.2.1 hRec
  have hEd := hRT.takeException_preserves_edscr el hLv rec (.inl hTy) s.regs._PC 0 entry t
    hCtx hQuiet hTake
  refine ⟨t, hHandler.trans hRun, ?_, ?_, ⟨hSpe, hSS⟩⟩
  · unfold ExceptionOutcomeFrom
    exact ⟨el, rec, s.regs._PC, 0, hLv.elim .inl (fun h => .inr (.inl h)),
      by rw [hTy]; rfl, hEL, hRecS, fun h => by rw [hTy] at h; cases h⟩
  · unfold EdscrOk; rw [hEd, hSame.1]; exact edscrOk_of_kmc kernel

private theorem copy_comm_see (k : Loc) (hk : k ≠ .bInt .SEE) (v : Int) (a r : Regs) :
    k.copy a (Register.SEE.set v r) = Register.SEE.set v (k.copy a r) := by
  cases k with
  | bInt b =>
    have hb : b ≠ .SEE := fun e => hk (e ▸ rfl)
    simp only [Loc.copy, Register.SEE, Regs.ref_Int]
    congr 1; funext x
    by_cases h1 : x = .SEE
    · subst h1; simp [RegMap.set, hb.symm]
    · by_cases h2 : x = b
      · subst h2; simp [RegMap.set, h1]
      · simp [RegMap.set, h1, h2]
  | field f => cases f <;> rfl
  | pstate f => cases f <;> rfl
  | _ => rfl

private theorem copy_absorb_see (v : Int) (a r : Regs) :
    (Loc.bInt .SEE).copy a (Register.SEE.set v r) = (Loc.bInt .SEE).copy a r := by
  simp only [Loc.copy, Register.SEE, Regs.ref_Int]
  congr 1; funext x
  by_cases hx : x = .SEE
  · subst hx; simp [RegMap.set]
  · simp [RegMap.set, hx]

private theorem execInvW_set_see
    [hU : IsaWitness.ModelIface.Step.S3Undef.Facts]
    {sX u : State} (v : Int) (hI : ExecInvW [.bInt .SEE] sX u) :
    ExecInvW [.bInt .SEE] sX {u with regs := Register.SEE.set v u.regs} := by
  have h1' : CycleExecReady {u with regs := Register.SEE.set v u.regs} :=
    hU.see_ready v hI.1.1.1
  have h2' : ExecFrame (Register.SEE.set v u.regs) := hI.1.1.2.1
  have h3' : KernelMaintainedCfg (Register.SEE.set v u.regs) := by
    have hK := hI.1.1.2.2.1
    refine ⟨?_, hK.edscrNonDebug, hK.mair.congr rfl rfl rfl rfl rfl rfl, hK.e0pd1⟩
    intro a hmem
    have hne : ∀ n, a ≠ .sysInt .SEE n := by
      have hAll : kernelMaintainedCfgAtoms.all
          (fun x => match x with | .sysInt .SEE _ => false | _ => true) = true := by decide
      have hx := List.all_eq_true.mp hAll a hmem
      intro n hb; subst hb; simp at hx
    cases a with
    | sysInt b n =>
      have hb : b ≠ .SEE := fun e => hne n (e ▸ rfl)
      have ha := hK.atoms (.sysInt b n) hmem
      simpa [Atom.holds, Register.SEE, Regs.ref_Int, RegMap.set, hb] using ha
    | _ => exact hK.atoms _ hmem
  have h4' : Register.ShouldAdvanceIT.get (Register.SEE.set v u.regs) = false := hI.1.1.2.2.2.1
  have h5' : ∀ va, Translate.cfgAt {u with regs := Register.SEE.set v u.regs} va =
      Translate.cfgAt sX va := fun va => (hU.see_cfgAt u v va).trans (hI.1.1.2.2.2.2.1 va)
  have h6' : Cycle.TakenInv sX {u with regs := Register.SEE.set v u.regs} :=
    takenInv_congr' rfl rfl hI.1.1.2.2.2.2.2
  have hAg' : Agree Iesb.entryReadLocs sX.regs (Register.SEE.set v u.regs) := by
    intro k hk
    have hne : k ≠ .bInt .SEE := by intro e; subst e; exact absurd hk (by decide)
    rw [copy_comm_see k hne v sX.regs u.regs, hI.1.2 k hk]
  have hRes' : Footprint.restore [.bInt .SEE] sX.regs (Register.SEE.set v u.regs) = sX.regs := by
    change (Loc.bInt .SEE).copy sX.regs (Register.SEE.set v u.regs) = sX.regs
    rw [copy_absorb_see]; exact hI.2
  exact ⟨⟨⟨h1', h2', h3', h4', h5', h6'⟩, hAg'⟩, hRes'⟩

private theorem retryHintInv'
    [hU : IsaWitness.ModelIface.Step.S3Undef.Facts]
    {sX u : State} (hI : ExecInvW [.bInt .SEE] sX u) :
    ExecInvW [.bInt .SEE] sX
      (BtiStep.bumpsState [4018] {u with regs := Register.SEE.set 104 u.regs}) := by
  have h1 := execInvW_set_see 104 hI
  let s1 := {u with regs := Register.SEE.set 104 u.regs}
  let s2 := BtiStep.bumpsState [4018] s1
  have hr : s2.regs = s1.regs := rfl
  have hm : s2.mem = s1.mem := rfl
  have ht : s2.tags = s1.tags := rfl
  have he : s2.events = s1.events := rfl
  exact ⟨⟨⟨hU.see_same_ready hr hm ht he h1.1.1.1, h1.1.1.2.1, h1.1.1.2.2.1, h1.1.1.2.2.2.1,
    fun va => (hU.see_same_cfgAt va hr).trans (h1.1.1.2.2.2.2.1 va),
    takenInv_congr' hm ht h1.1.1.2.2.2.2.2⟩, h1.1.2⟩, h1.2⟩

private theorem retryEod'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hU : IsaWitness.ModelIface.Step.S3Undef.Facts]
    {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW [.bInt .SEE] sX u) :
    __ArmCertEndOfDecode () u = .ok () u ∨
    ∃ tE, __ArmCertEndOfDecode () u = .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExcTakenDone [.bInt .SEE] sX tE := by
  have hEW := h.1.1
  have hUsr := hEW.1.1.user
  cases hbti : featureAt u.regs .FEAT_BTI
  · exact .inl (hEod.eod_off u hbti)
  · rw [hEod.eod_on_btc u hbti hUsr.aarch64 hUsr.aa64el0,
        hEod.btc_run u hbti hUsr.aarch64 hUsr.aa64el0]
    split
    · rw [hEod.bteAt_run]
      obtain ⟨el, rec, entry, tE, hLv, hTy, hSame, hCtx, hQuiet, hTake, hRun, hEL, hRec,
        hIt, hEnc, hSpe, hSS⟩ :=
        hU.bti_take u hEW.1 hEW.2.1.1.1 hEW.2.1.1.2.1 hEW.2.1.2 hEW.2.2.2.1
      have hEd := hRT.takeException_preserves_edscr el hLv rec (.inr (.inl hTy))
        u.regs._PC 0 entry tE
        hCtx hQuiet hTake
      have hTr := hRT.receipt_transport_see_mem el rec u.regs._PC 0 hLv sX entry tE ha64
        (hSame.1 ▸ h.2) (hSame.2.2.1.trans hEW.2.2.2.2.2.1) hRec
      obtain ⟨q, d, hR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hTr
      have hMem : TakenMem sX tE := by
        have htm : tE.mem = u.mem := h7.trans hSame.2.1
        have hmemOf : Translate.memOf tE = Translate.memOf u := by
          funext x; simp [Translate.memOf, htm]
        have hti := hEW.2.2.2.2.2
        refine ⟨h8, fun a hne => ?_⟩
        rcases hti.2.1 a (by rw [← htm]; exact hne) with hOk | ⟨va, c, acc, hcfg, d, hd, hle, hlt⟩
        · exact .inl hOk
        · exact .inr ⟨va, c, acc, hcfg, d, hd, hle, hlt,
            by rw [hmemOf]; exact (hti.2.2.1 va c acc hcfg d hd).1⟩
      have hRm : ReceiptMem TakenMem
          { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bInt .SEE] }
          el rec u.regs._PC 0 sX tE :=
        ⟨q, d, hR, h1, h2, h3, h4, h5, h6, hMem⟩
      obtain ⟨t, hSync, hEdSync⟩ := hSE.syncEnd_of_epilogueReady tE hSpe hSS hIt (.inl hEnc)
      refine .inr ⟨tE, hRun, ExceptionClass.ofException rec.exceptype, ?_, t, hSync, ?_⟩
      · exact ⟨el, rec, u.regs._PC, 0, hLv.elim .inl (fun h => .inr (.inl h)), rfl, hEL, hRm,
          fun h => by rw [hTy] at h; cases h⟩
      · unfold EdscrOk; rw [hEdSync, hEd, hSame.1]; exact edscrOk_of_kmc hEW.2.2.1
    · exact .inl rfl

/-- D903: closes `S3V2Top.Leaves.retryRun` (v10 `S3RetryRunV2`). -/
theorem retryRun
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hU : IsaWitness.ModelIface.Step.S3Undef.Facts] :
    S3V2F.retryRun := by
  intro real _ drawn sX u w ha64 h tail
  have taken : ∀ tE, (__DecodeA64 (real := real) u.regs._PC.toNat w : SailM Unit) u =
      .error (.User (.Error_ExceptionTaken ())) tE → ExcTakenDone [.bInt .SEE] sX tE →
      ∃ e tE t,
        (__DecodeA64 (real := real) u.regs._PC.toNat w : SailM Unit) u = .error (.User e) tE ∧
        RetryEndV2 w drawn e sX tE t ∧ EdscrOk t ∧ RetryHandlerV2 drawn e tE t := by
    intro tE he hDone
    obtain ⟨cls, hout, t, hend, hed⟩ := hDone
    exact ⟨_, _, _, he, .inr ⟨rfl, .inr ⟨cls, hout, hend⟩⟩, hed, .inr ⟨rfl, hend.1⟩⟩
  unfold RetryTailV2 at tail
  dsimp only at tail
  rcases tail with hB | ⟨hw, hC⟩
  · rcases retryEod' ha64 h with hok | ⟨tE, he, hd⟩
    · have hEW := h.1.1
      obtain ⟨t, hh, hexc, hed, _⟩ := undefined_entryV2 u hEW.1 hEW.2.1.1 hEW.2.2.1
        drawn.1 drawn.2 (.Error_Undefined ()) rfl
      refine ⟨.Error_Undefined (), u, t, ?_, .inl ⟨rfl, hh, hexc⟩, hed, .inl hh⟩
      rw [hB]; simp only [bind, EStateM.bind, hok]; rfl
    · apply taken tE _ hd
      rw [hB]; simp only [bind, EStateM.bind, he]
  · have hi := retryHintInv' h
    rcases retryEod' ha64 hi with hok | ⟨tE, he, hd⟩
    · have ho : EarlyEndDone
          (BtiStep.bumpsState [4018] {u with regs := Register.SEE.set 104 u.regs}) :=
        (earlyEndDone_of_execW hi.1.1).2
      obtain ⟨t, hend, hpost, hfinal, hed⟩ := ho
      refine ⟨.Error_ExceptionTaken (), _, t, ?_,
        .inr ⟨rfl, .inl ⟨hw, hi.1.1.1.1.user.el0, hpost, hfinal⟩⟩, hed, .inr ⟨rfl, hend⟩⟩
      rw [hC]; simp only [EStateM.bind, hok]; rfl
    · apply taken tE _ hd
      rw [hC]; simp only [EStateM.bind, he]

end IsaWitness.Std.Cycle.Proof.S3V2Surge
