/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.DcVaLeaves
public import IsaWitness.Cycle.Proof.S3V2.El3TrapsGap
public import IsaWitness.Cycle.Proof.S3V2.PartMid
public import IsaWitness.ModelIface.Step.Interface.S3SysRegDispatch
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers

@[expose] public noncomputable section
/-!
# S3 V2 `sysRegDispatchClosedPt357_proved` (D1058)

Discharges `S3V2Top.Facts.sysRegDispatchClosedPt357_proved` from
`Step.S3SysRegDispatch.Facts`, `Step.S3SyncEnd.Facts`, `Step.S3ExecChain.Facts`,
`Arch.S3El3Traps.Facts`, `Arch.S3Fetch.Facts`, `ModelFacts.ForArch`,
`CfgAtControlLocal`, `s4_fetchInstr_stmt`, and single-alt translation (C9-clean).
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace IsaWitness.Cycle.Proof.S3V2.SysRegDispatch
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3SysRegDispatch
open IsaWitness.Cycle.Proof.S3V2.DcVaLeaves
open IsaWitness.Cycle.Proof.S3V2.El3TrapsGap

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

private def sysRegWatchLocs : List Loc :=
  [.field .FeatureImpl, .bBitVec_64 .SCR_EL3, .bBitVec_64 .CPTR_EL3,
   .bBitVec_64 .PMUSERENR_EL0, .bBitVec_64 .MDSCR_EL1,
   .bInt .NUM_BREAKPOINTS, .bInt .NUM_WATCHPOINTS, .bInt .__num_ctx_breakpoints]

private def isWatchLoc : Loc → Bool
  | .field .FeatureImpl => true
  | .bBitVec_64 .SCR_EL3 => true
  | .bBitVec_64 .CPTR_EL3 => true
  | .bBitVec_64 .PMUSERENR_EL0 => true
  | .bBitVec_64 .MDSCR_EL1 => true
  | .bInt .NUM_BREAKPOINTS => true
  | .bInt .NUM_WATCHPOINTS => true
  | .bInt .__num_ctx_breakpoints => true
  | _ => false

private theorem overlap_watch_false {a b : Loc} (ha : a ∈ sysRegWatchLocs)
    (hb : isWatchLoc b = false) : UserView.LocAlg.overlap a b = false := by
  unfold sysRegWatchLocs at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  have hne : a ≠ b := by
    intro h; subst h
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [isWatchLoc] at hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases b <;>
    first
      | rfl
      | (unfold UserView.LocAlg.overlap; simpa [beq_eq_false_iff_ne] using hne)

private theorem gap_not_watch :
    (Cycle.takenLocs ++ CycleAmbient.tail ++
      [Loc.bBool .«__ExclusiveMonitorSet», .field .RC, .bInt .SEE]).all
      (fun b => !isWatchLoc b) = true := by
  decide +kernel

private theorem userMid_not_watch :
    IsaWitness.ModelIface.Step.S3ExecChain.userMidFp.all
      (fun b => !isWatchLoc b) = true := by
  decide +kernel

private theorem watch_disj_gap :
    ∀ a ∈ sysRegWatchLocs,
      ∀ b ∈ Cycle.takenLocs ++ CycleAmbient.tail ++
          [Loc.bBool .«__ExclusiveMonitorSet», .field .RC, .bInt .SEE],
        UserView.LocAlg.overlap a b = false := by
  intro a ha b hb
  have h1 := List.all_eq_true.1 gap_not_watch b hb
  exact overlap_watch_false ha (by simpa using h1)

private theorem watch_disj_userMid :
    ∀ a ∈ sysRegWatchLocs, ∀ b ∈ IsaWitness.ModelIface.Step.S3ExecChain.userMidFp,
      UserView.LocAlg.overlap a b = false := by
  intro a ha b hb
  have h1 := List.all_eq_true.1 userMid_not_watch b hb
  exact overlap_watch_false ha (by simpa using h1)

private theorem agreeAt_of_restore {l : Loc} {W : Footprint} {a b : Regs}
    (hd : ∀ l' ∈ W, UserView.LocAlg.overlap l l' = false)
    (h : Footprint.restore W a b = a) : UserView.LocAlg.AgreeAt l b a := by
  unfold UserView.LocAlg.AgreeAt
  calc l.copy b a = l.copy b (Footprint.restore W a b) := by rw [h]
    _ = Footprint.restore W a (l.copy b b) := UserView.LocAlg.copy_restore_comm hd _ _ _
    _ = a := by rw [UserView.LocAlg.copy_self, h]

private theorem eq_of_agree_b64 {k : ArmFull.Bank_BitVec_64} {a b : Regs}
    (h : UserView.LocAlg.AgreeAt (.bBitVec_64 k) b a) :
    b.bank_BitVec_64 k = a.bank_BitVec_64 k := by
  have := congrArg (fun q : Regs => q.bank_BitVec_64 k) h
  simpa [Loc.copy, RegMap.set] using this

private theorem eq_of_agree_bInt {k : ArmFull.Bank_Int} {a b : Regs}
    (h : UserView.LocAlg.AgreeAt (.bInt k) b a) :
    b.bank_Int k = a.bank_Int k := by
  have := congrArg (fun q : Regs => q.bank_Int k) h
  simpa [Loc.copy, RegMap.set] using this

private theorem eq_of_agree_feat {a b : Regs}
    (h : UserView.LocAlg.AgreeAt (.field .FeatureImpl) b a) :
    b.FeatureImpl = a.FeatureImpl := by
  have := congrArg (fun q : Regs => q.FeatureImpl) h
  simpa [Loc.copy] using this

private theorem reachExec_watch_eq
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    {canon inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hCL : ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c acc) (hReach : ReachExec s sF sX drawn w) :
    ∀ l ∈ sysRegWatchLocs, UserView.LocAlg.AgreeAt l sX.regs s.regs := by
  obtain ⟨s4, hRF, hF, hMid⟩ := hReach
  obtain ⟨hRegsF, hCF, _, hregs4, _⟩ :=
    IsaWitness.Std.Cycle.Proof.S3V2.fetchInstr_ok_facts_v2 hCL hSA hS4 H hRF hF
  obtain ⟨sX', hMid', _, _, _, _, _, hResMid⟩ := hEC.userMid_step sF .__A64 w hCF
  have hsX : sX' = sX := (EStateM.Result.ok.inj (hMid'.symm.trans hMid)).2
  subst hsX
  intro l hl
  have h1 := agreeAt_of_restore (watch_disj_userMid l hl) hResMid
  have h2 : UserView.LocAlg.AgreeAt l sF.regs s.regs := by
    unfold UserView.LocAlg.AgreeAt
    rw [hRegsF, fetchRegs, hregs4]
    simp only [IsaWitness.Std.Cycle.Proof.S3V2.prefixRegFn, Register.InGuardedPage,
      Register.__InstructionStep, Register.BTypeCompatible, Register._EDSCR,
      Regs.ref_Bool, Regs.ref_BitVec_32]
    unfold sysRegWatchLocs at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Loc.copy]
    · simpa [Loc.copy] using UserView.LocAlg.copy_self (.bBitVec_64 .SCR_EL3) s.regs
    · simpa [Loc.copy] using UserView.LocAlg.copy_self (.bBitVec_64 .CPTR_EL3) s.regs
    · simpa [Loc.copy] using UserView.LocAlg.copy_self (.bBitVec_64 .PMUSERENR_EL0) s.regs
    · simpa [Loc.copy] using UserView.LocAlg.copy_self (.bBitVec_64 .MDSCR_EL1) s.regs
    · simpa [Loc.copy] using UserView.LocAlg.copy_self (.bInt .NUM_BREAKPOINTS) s.regs
    · simpa [Loc.copy] using UserView.LocAlg.copy_self (.bInt .NUM_WATCHPOINTS) s.regs
    · simpa [Loc.copy] using UserView.LocAlg.copy_self (.bInt .__num_ctx_breakpoints) s.regs
  unfold UserView.LocAlg.AgreeAt at h1 h2 ⊢
  unfold sysRegWatchLocs at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e1 := eq_of_agree_feat h1; have e2 := eq_of_agree_feat h2
    simp [Loc.copy, e1, e2]
  · have e1 := eq_of_agree_b64 h1; have e2 := eq_of_agree_b64 h2
    simpa [Loc.copy, e1, e2] using UserView.LocAlg.copy_self (.bBitVec_64 .SCR_EL3) s.regs
  · have e1 := eq_of_agree_b64 h1; have e2 := eq_of_agree_b64 h2
    simpa [Loc.copy, e1, e2] using UserView.LocAlg.copy_self (.bBitVec_64 .CPTR_EL3) s.regs
  · have e1 := eq_of_agree_b64 h1; have e2 := eq_of_agree_b64 h2
    simpa [Loc.copy, e1, e2] using UserView.LocAlg.copy_self (.bBitVec_64 .PMUSERENR_EL0) s.regs
  · have e1 := eq_of_agree_b64 h1; have e2 := eq_of_agree_b64 h2
    simpa [Loc.copy, e1, e2] using UserView.LocAlg.copy_self (.bBitVec_64 .MDSCR_EL1) s.regs
  · have e1 := eq_of_agree_bInt h1; have e2 := eq_of_agree_bInt h2
    simpa [Loc.copy, e1, e2] using UserView.LocAlg.copy_self (.bInt .NUM_BREAKPOINTS) s.regs
  · have e1 := eq_of_agree_bInt h1; have e2 := eq_of_agree_bInt h2
    simpa [Loc.copy, e1, e2] using UserView.LocAlg.copy_self (.bInt .NUM_WATCHPOINTS) s.regs
  · have e1 := eq_of_agree_bInt h1; have e2 := eq_of_agree_bInt h2
    simpa [Loc.copy, e1, e2] using UserView.LocAlg.copy_self (.bInt .__num_ctx_breakpoints) s.regs

private theorem notImpDef_int {op0 crn : Int}
    (h : SysGen.NotImpDefEnc (BitVec.ofInt 2 op0) (BitVec.ofInt 4 crn)) :
    ¬ ((op0 = 1 ∨ op0 = 3) ∧ (crn = 11 ∨ crn = 15)) := by
  rintro ⟨rfl | rfl, rfl | rfl⟩ <;> simp [SysGen.NotImpDefEnc] at h

private theorem trapAllOK_of_facts
    [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [hSR : IsaWitness.ModelIface.Step.S3SysRegDispatch.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {W : Footprint} {sX : State}
    (hFoot : ∃ (ws : List Loc) (cs : List CallKind),
      W = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈ ws, l ∈ Cycle.takenLocs)
    (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h3 : haveEL sX.regs EL3 = true) :
    TrapAllOK W sX (ExcTakenDone W sX) := by
  intro target ec hT hec u hu
  rcases hT with rfl | ⟨rfl, he2⟩ | rfl
  · obtain ⟨final, mid, rec, hrun, hNoFarB, hEL, hmr, hmm, hmt, hRec, hEdF⟩ :=
      hSR.sysTrap12_receipt edscr12 hu 1#2 ec hec (Or.inl rfl)
    have hNoFar : reportsFar rec.exceptype = true →
        final.regs.bank_BitVec_64 (Cycle.farOf 1#2) = rec.vaddress := by
      rw [hNoFarB]; intro h; cases h
    exact ⟨final, hrun, excTakenDone_of_receipt12 hFp ha64 hu rfl rfl hu.1.1.2.2.2.2.2
      hmr hmm hmt (Or.inl rfl) hEL (fun h => absurd h (by decide)) hNoFar hRec hEdF⟩
  · obtain ⟨final, mid, rec, hrun, hNoFarB, hEL, hmr, hmm, hmt, hRec, hEdF⟩ :=
      hSR.sysTrap12_receipt edscr12 hu 2#2 ec hec (Or.inr ⟨rfl, he2⟩)
    have hNoFar : reportsFar rec.exceptype = true →
        final.regs.bank_BitVec_64 (Cycle.farOf 2#2) = rec.vaddress := by
      rw [hNoFarB]; intro h; cases h
    exact ⟨final, hrun, excTakenDone_of_receipt12 hFp ha64 hu rfl rfl hu.1.1.2.2.2.2.2
      hmr hmm hmt (Or.inr rfl) hEL (fun _ => (el2At_eq hu).trans he2) hNoFar hRec hEdF⟩
  · obtain ⟨final, mid, rec, hrun, hNoFarB, hmr, hmm, hmt, hRec, hEdF⟩ :=
      hSR.sysTrap3_receipt hu ec hec h3
    obtain ⟨q, d, hR, h1, h2, h3r, h4, h5, h6, h7, h8⟩ := hRec
    have hRu : q.Reads 3#2 rec 0 u :=
      hEl3.reads_transport_agree q 3#2 rec 0 (by decide) u mid hu.1.1.1.1.user.aarch64
        (fun l _ => by rw [hmr]; exact UserView.LocAlg.copy_self l u.regs) hR
    have hRecU : Receipt entrySub 3#2 rec u.regs._PC 0 u final :=
      ⟨q, d, hRu, h1, h2, by rw [← hmr]; exact h3r, h4, h5,
        by rw [← hmr]; exact h6, h7.trans hmm, h8.trans hmt⟩
    have hW3 := writeFpOK3_of_gapFp hFoot hFp
    exact ⟨final, hrun,
      excTakenDone_of_receipt3 ha64 hu hFp.2.1 hFp.2.2 hW3 hNoFarB hRecU hEdF⟩

theorem dispatchAtGap (canon : InventoryWitnesses)
    (hCL : ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hSFetch : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    {W : Footprint} {sX : State} (hGap : GapCtx canon W sX)
    (hSpm : SysGen.SpmOffAt W sX) (hPmuSw : PmuSwOffAt W sX)
    (hNoPie : featureAt sX.regs .FEAT_S1PIE = false)
    (hNoPoe : featureAt sX.regs .FEAT_S1POE = false)
    (hTdcc : tdccAtom.holds sX.regs = true) :
    haveEL sX.regs EL3 = true ∧ DispatchInvs W sX := by
  obtain ⟨inv, s, c, acc0, sF, drawn, w, H, hReach⟩ := hGap.reach
  obtain ⟨ws, cs, hWeq, hws⟩ := hGap.foot
  have hReachAg := reachExec_watch_eq hCL hSA hS4 H hReach
  have hWdisj : ∀ l ∈ sysRegWatchLocs, ∀ l' ∈ W, UserView.LocAlg.overlap l l' = false := by
    intro l hl l' hl'
    rw [hWeq] at hl'
    exact watch_disj_gap l hl l' (mem_gapFp hws hl')
  have hAgSX : ∀ l ∈ sysRegWatchLocs, ∀ u, ExecInvW W sX u →
      UserView.LocAlg.AgreeAt l u.regs sX.regs :=
    fun l hl u hu => agreeAt_of_restore (hWdisj l hl) hu.2
  have hFeatSX : sX.regs.FeatureImpl = s.regs.FeatureImpl :=
    eq_of_agree_feat (hReachAg _ (by simp [sysRegWatchLocs]))
  have hScrSX : Register.SCR_EL3.get sX.regs = Register.SCR_EL3.get s.regs :=
    eq_of_agree_b64 (hReachAg _ (by simp [sysRegWatchLocs]))
  have hCptrSX : Register.CPTR_EL3.get sX.regs = Register.CPTR_EL3.get s.regs :=
    eq_of_agree_b64 (hReachAg _ (by simp [sysRegWatchLocs]))
  have hPmuSX : Register.PMUSERENR_EL0.get sX.regs = Register.PMUSERENR_EL0.get s.regs :=
    eq_of_agree_b64 (hReachAg _ (by simp [sysRegWatchLocs]))
  have hNbSX : Register.NUM_BREAKPOINTS.get sX.regs = Register.NUM_BREAKPOINTS.get s.regs :=
    eq_of_agree_bInt (hReachAg _ (by simp [sysRegWatchLocs]))
  have hNwSX : Register.NUM_WATCHPOINTS.get sX.regs = Register.NUM_WATCHPOINTS.get s.regs :=
    eq_of_agree_bInt (hReachAg _ (by simp [sysRegWatchLocs]))
  have hNcSX : Register.__num_ctx_breakpoints.get sX.regs =
      Register.__num_ctx_breakpoints.get s.regs :=
    eq_of_agree_bInt (hReachAg _ (by simp [sysRegWatchLocs]))
  have h3SX : haveEL sX.regs EL3 = true := by
    unfold haveEL featureAt; rw [hFeatSX]; exact H.nonSecure.2.1
  have hTdccSX : BitVec.extractLsb' 12 1 (Register.MDSCR_EL1.get sX.regs) = 1#1 := by
    simpa [tdccAtom, Atom.holds, beq_iff_eq] using hTdcc
  have hPienSX : _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get sX.regs) = 0#1 := by
    rw [hScrSX]
    exact H.el3SysTrapRes0.2
      (by unfold featureAt at hNoPie ⊢; rwa [← hFeatSX])
      (by unfold featureAt at hNoPoe ⊢; rwa [← hFeatSX])
  have hEsmS : _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) = 0#1 :=
    H.el3SysTrapRes0.1 H.syncCfg.1.2.2.2.1
  have hPmuOffS : Register.PMUSERENR_EL0.get s.regs &&& 61#64 = 0#64 := H.pmuUserOff
  have hDbgS : DebugResourcesWellFormed s.regs := H.ready.census.debugResources
  have hInvs : DispatchInvs W sX := {
    spmOff := fun u hu => hSpm u hu
    pmuSwOff := fun u hu => hPmuSw u hu
    pmuUserOff := fun u hu => by
      have hP : Register.PMUSERENR_EL0.get u.regs = Register.PMUSERENR_EL0.get s.regs :=
        (eq_of_agree_b64 (hAgSX _ (by simp [sysRegWatchLocs]) u hu)).trans hPmuSX
      rw [hP]; exact hPmuOffS
    noPie := hNoPie
    noPoe := hNoPoe
    tdccSX := hTdccSX
    hd := fun u hu => by
      have hF : u.regs.FeatureImpl = s.regs.FeatureImpl :=
        (eq_of_agree_feat (hAgSX _ (by simp [sysRegWatchLocs]) u hu)).trans hFeatSX
      have h1 : Register.NUM_BREAKPOINTS.get u.regs = Register.NUM_BREAKPOINTS.get s.regs :=
        (eq_of_agree_bInt (hAgSX _ (by simp [sysRegWatchLocs]) u hu)).trans hNbSX
      have h2 : Register.NUM_WATCHPOINTS.get u.regs = Register.NUM_WATCHPOINTS.get s.regs :=
        (eq_of_agree_bInt (hAgSX _ (by simp [sysRegWatchLocs]) u hu)).trans hNwSX
      have h3 : Register.__num_ctx_breakpoints.get u.regs =
          Register.__num_ctx_breakpoints.get s.regs :=
        (eq_of_agree_bInt (hAgSX _ (by simp [sysRegWatchLocs]) u hu)).trans hNcSX
      have hlim : debugCountLimit u.regs = debugCountLimit s.regs := by
        unfold debugCountLimit featureAt; rw [hF]
      unfold DebugResourcesWellFormed at hDbgS ⊢
      simp only [hlim, h1, h2, h3]; exact hDbgS
    haltedFalse := fun u hu => hSFetch.haltedAt_of_off hu.1.1.1.1.off
    hel3 := fun u hu => by
      have hF : u.regs.FeatureImpl = sX.regs.FeatureImpl :=
        eq_of_agree_feat (hAgSX _ (by simp [sysRegWatchLocs]) u hu)
      unfold haveEL featureAt at h3SX ⊢; rw [hF]; exact h3SX
    htdcc := fun u hu => by
      have hM : Register.MDSCR_EL1.get u.regs = Register.MDSCR_EL1.get sX.regs :=
        eq_of_agree_b64 (hAgSX _ (by simp [sysRegWatchLocs]) u hu)
      rw [hM]; exact hTdccSX
    hcptrEsm := fun u hu => by
      have hC : Register.CPTR_EL3.get u.regs = Register.CPTR_EL3.get s.regs :=
        (eq_of_agree_b64 (hAgSX _ (by simp [sysRegWatchLocs]) u hu)).trans hCptrSX
      rw [hC]; exact hEsmS
    hscrPien := fun u hu => by
      have hS : Register.SCR_EL3.get u.regs = Register.SCR_EL3.get sX.regs :=
        eq_of_agree_b64 (hAgSX _ (by simp [sysRegWatchLocs]) u hu)
      rw [hS]; exact hPienSX
    hpien := hPienSX
    hnoPieU := fun u hu => by
      have hF : u.regs.FeatureImpl = sX.regs.FeatureImpl :=
        eq_of_agree_feat (hAgSX _ (by simp [sysRegWatchLocs]) u hu)
      unfold featureAt at hNoPie ⊢; rw [hF]; exact hNoPie
    hnoPoeU := fun u hu => by
      have hF : u.regs.FeatureImpl = sX.regs.FeatureImpl :=
        eq_of_agree_feat (hAgSX _ (by simp [sysRegWatchLocs]) u hu)
      unfold featureAt at hNoPoe ⊢; rw [hF]; exact hNoPoe
  }
  exact ⟨h3SX, hInvs⟩

/-- D1058: discharges `S3V2Top.Facts.sysRegDispatchClosedPt357_proved` (C9-clean). -/
theorem sysRegDispatchClosedPt357_proved (canon : InventoryWitnesses)
    (hCL : ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hSR : IsaWitness.ModelIface.Step.S3SysRegDispatch.Facts]
    [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [hSFetch : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts] :
    SysRegDispatchClosedPt357 canon := by
  intro W sX hGap hFp _hDisj ha64 hSpm hPmuSw hNoPie hNoPoe hTdcc
  obtain ⟨h3SX, hInvs⟩ :=
    dispatchAtGap canon hCL hSA hS4 hGap hSpm hPmuSw hNoPie hNoPoe hTdcc
  have hTrap : TrapAllOK W sX (ExcTakenDone W sX) :=
    trapAllOK_of_facts hGap.foot hFp ha64 h3SX
  refine ⟨?_, ?_⟩
  · intro op0 op1 crn crm op2 t ht hRange hNotImp hNotPmxev u hu
    exact stepOK_to_runOK2 (hSR.sysRegRead_step hTrap hInvs op0 op1 crn crm op2 t
      ht hRange (notImpDef_int hNotImp) hNotPmxev u hu)
  · intro op0 op1 crn crm op2 t ht hRange hNotImp hNotPmu hNotDbg hNotGic u hu
    exact stepOK_to_runOK2 (hSR.sysRegWrite_step hTrap hInvs op0 op1 crn crm op2 t
      ht hRange (notImpDef_int hNotImp) hNotPmu hNotDbg hNotGic u hu)

end IsaWitness.Cycle.Proof.S3V2.SysRegDispatch
