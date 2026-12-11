/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
public import IsaWitness.Std.Cycle.Proof.S3ExcSat
public import IsaWitness.Std.Cycle.Proof.S5EndOfInstr
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Proof.S3ExcSat
import all IsaWitness.Std.Cycle.Proof.S5EndOfInstr
import all IsaWitness.Std.Arch.Exception.Internal.RdFrames
import all IsaWitness.Std.Arch.Exception.Internal.PcValue
import all IsaWitness.Std.Arch.Exception.Internal.SpsrValues
import all IsaWitness.Std.Arch.Exception.Internal.ReadsExist
import all IsaWitness.Std.Arch.Exception.Internal.EcCongr
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

/-!
# S3 Combined Amendment: Synchronous-Taken Exception Branch Satisfiability Witness

Proves `s3_exc_sync_taken_sat`: non-vacuous satisfiability of the signed `SyncEntry.taken` /
`CycleExc` / `CycleOutcome` / `S3Conclusion` branch via a concrete 64-bit `LDR` data abort
(`witStateLdr` from `PilotC1`).
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.Forms.LoadStore IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.LdstKit IsaWitness.Std.Debug IsaWitness.Std.Debug.Off IsaWitness.Std.Kit.Closure.WKeep IsaWitness.Std.UserView.CycleExecuteFrames IsaWitness.Std.BtiStep

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-! ## 1. Inventory and Witness Helpers -/

private noncomputable def invLdr : InventoryWitnesses
  | .«ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned» => some LdrImmU.witness
  | _ => none

private theorem witLdrWord_classifyForm :
    classifyForm witLdrWord = some .«ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned» := rfl

/-! ## 2. `userEnd` → `SyncEnd` + `_EDSCR` Preservation -/

private theorem c1_userEnd_syncEnd {s : State} (ready : UserView.CycleEpilogueReady s)
    (hbt : Register.__BranchTaken.get s.regs = true) :
    ∃ t, SyncEnd s t ∧
      t.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR := by
  let Inv (u : State) : Prop :=
    u.regs._PC = s.regs._PC ∧
    u.regs.PSTATE.BTYPE =
      (if (Register.__ThisInstr.get s.regs).extractLsb' 12 20 != 0b11010110100111110000#20
       then s.regs.BTypeNext else s.regs.PSTATE.BTYPE) ∧
    u.regs.BTypeNext = 0#2 ∧
    Register.InGuardedPage.get u.regs = false ∧
    u.regs.PSTATE.EL = s.regs.PSTATE.EL ∧
    u.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 ∧
    u.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR ∧
    u.regs.ShouldAdvanceSS = s.regs.ShouldAdvanceSS ∧
    UserView.CycleEndRouting u = UserView.CycleEndRouting s ∧
    u.mem = s.mem ∧ u.tags = s.tags ∧ u.choiceState = s.choiceState
  have hCore : Runs UserView.userEndCore s (fun _ u => Inv u) := by
    have hIt : ∀ u : State, Inv u → Runs (AArch32_ITAdvance ()) u (fun _ v => Inv v) := by
      intro u hu
      unfold AArch32_ITAdvance
      refine Runs.bind ⟨u.regs.PSTATE, u, rfl, ?_⟩
      apply Runs.ite
      · intro _; exact ⟨(), _, rfl, hu⟩
      · intro _; exact ⟨(), _, rfl, hu⟩
    have hAdv : ∀ u : State, Inv u → Runs UserView.coreAdvance u (fun _ v => Inv v) := by
      intro u hu
      unfold UserView.coreAdvance
      refine Runs.bind ⟨u.regs.ShouldAdvanceIT, u, rfl, ?_⟩
      apply Runs.ite
      · intro _
        refine Runs.bind ?_
        exact Runs.mono (hIt u hu) fun _ v hv =>
          Runs.bind ⟨v.regs.ShouldAdvanceSS, v, rfl, Runs.pure hv⟩
      · intro _
        simpa only [pure_bind] using
          (Runs.bind ⟨u.regs.ShouldAdvanceSS, u, rfl, Runs.pure (P := fun _ v => Inv v) hu⟩ :
            Runs (readReg Register.ShouldAdvanceSS >>= fun _ => pure ()) u _)
    have hPc : ∀ u : State,
        u.regs.__BranchTaken = true →
        u.regs._PC = s.regs._PC →
        u.regs.PSTATE.BTYPE =
          (if (Register.__ThisInstr.get s.regs).extractLsb' 12 20 != 0b11010110100111110000#20
           then s.regs.BTypeNext else s.regs.PSTATE.BTYPE) →
        Register.InGuardedPage.get u.regs = false →
        u.regs.PSTATE.EL = s.regs.PSTATE.EL →
        u.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 →
        u.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR →
        u.regs.ShouldAdvanceSS = s.regs.ShouldAdvanceSS →
        UserView.CycleEndRouting u = UserView.CycleEndRouting s →
        u.mem = s.mem → u.tags = s.tags → u.choiceState = s.choiceState →
        Runs UserView.corePC u (fun _ v => Inv v) := by
      intro u hbtu hpc hbtp higp hel h64 hed hss hrt hmem htags hch
      let st0 : State := { u with regs := { u.regs with BTypeNext := 0#2 } }
      have hInv0 : Inv st0 := ⟨hpc, hbtp, rfl, higp, hel, h64, hed, hss, hrt, hmem, htags, hch⟩
      unfold UserView.corePC
      refine Runs.bind ⟨(), st0, rfl, ?_⟩
      refine Runs.bind ⟨st0.regs.__BranchTaken, st0, rfl, ?_⟩
      dsimp only
      have hnb : (!st0.regs.__BranchTaken) = false := by
        change (!u.regs.__BranchTaken) = false; rw [hbtu]; rfl
      rw [hnb]
      simp only [Bool.false_eq_true, ite_false]
      exact hAdv st0 hInv0
    let st1 : State := { s with regs := Register.InGuardedPage.set false s.regs }
    unfold UserView.userEndCore
    refine Runs.bind ⟨(), st1, rfl, ?_⟩
    refine Runs.bind ⟨_, st1, rfl, ?_⟩
    have hthis : (Register.__ThisInstr.get st1.regs).extractLsb' 12 20 =
        (Register.__ThisInstr.get s.regs).extractLsb' 12 20 := rfl
    apply Runs.ite
    · intro hcond
      let st2 : State := { st1 with regs := { st1.regs with PSTATE :=
        { st1.regs.PSTATE with BTYPE := st1.regs.BTypeNext } } }
      refine Runs.bind ⟨(), st2, rfl, hPc st2 hbt rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
      have hc' : ((Register.__ThisInstr.get s.regs).extractLsb' 12 20 != 0b11010110100111110000#20) = true := hcond
      simp only [hc', ite_true]; rfl
    · intro hcond
      refine hPc st1 hbt rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hc' : ((Register.__ThisInstr.get s.regs).extractLsb' 12 20 != 0b11010110100111110000#20) = false := by
        cases h : ((Register.__ThisInstr.get s.regs).extractLsb' 12 20 != 0b11010110100111110000#20)
        · rfl
        · exact absurd h hcond
      simp only [hc', Bool.false_eq_true, ite_false]; rfl
  obtain ⟨idle, step⟩ := (UserView.cycleEpilogueReady_iff s).1 ready
  obtain ⟨_, u, hCoreRun, hpcU, hbtpU, hbtnU, higpU, hElU, h64U, hedU, hSsU, hRouteU, hMemU, hTagsU, hChU⟩ := hCore
  have readSs : (readReg Register.ShouldAdvanceSS : SailM Bool) u = .ok u.regs.ShouldAdvanceSS u := rfl
  have mkPost : ∀ v : State,
      v.regs = u.regs → v.mem = u.mem → v.tags = u.tags → v.choiceState = u.choiceState →
      UserView.userEnd s = .ok () v →
      SyncEnd s v ∧ v.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR := by
    intro v hrv hmv htv hcv hend
    refine ⟨?_, by rw [hrv]; exact hedU⟩
    rw [syncEnd_iff]
    refine ⟨hend, ?_, by rw [hrv, h64U], by rw [hrv, h64U]⟩
    exact {
      pcAdvance := by rw [hrv, hpcU, hbt]; rfl
      btypeUpdate := fun hne => by
        have hbeq : ((Register.__ThisInstr.get s.regs).extractLsb' 12 20 != 0b11010110100111110000#20) = true := by
          unfold bne
          cases h : ((Register.__ThisInstr.get s.regs).extractLsb' 12 20 == 0b11010110100111110000#20)
          · rfl
          · exact absurd (eq_of_beq h) hne
        rw [hrv, hbtpU, hbeq]; rfl
      btypeNextZero := by rw [hrv]; exact hbtnU
      notGuarded := by rw [hrv]; exact higpU
      elPreserved := by rw [hrv]; exact hElU
      memPreserved := hmv.trans hMemU
      tagsPreserved := htv.trans hTagsU
      choicePreserved := hcv.trans hChU
    }
  cases hss : u.regs.ShouldAdvanceSS
  · have hEndU : UserView.userEnd s = .ok () u := by
      rw [UserView.userEnd_eq_core]
      simp only [bind, EStateM.bind, Debug.Off.spePost_idle_run s idle, hCoreRun, readSs, hss,
        Bool.false_eq_true, ite_false, pure, EStateM.pure]
    exact ⟨u, mkPost u rfl rfl rfl rfl hEndU⟩
  · have hR : UserView.CycleEndRouting u := hRouteU ▸ step (hSsU.symm.trans hss)
    obtain ⟨noRme, has3, ns, h32, h64, allowEL2, disabled⟩ := (UserView.cycleEndRouting_iff u).1 hR
    obtain ⟨_, v, hSsRun, hRegsV⟩ := UserView.CycleEndRoute.ssAdvance_off_at u noRme has3 ns h32 h64 allowEL2 disabled
    have hnr := ssAdvance_nonReg u () v hSsRun
    have hEndV : UserView.userEnd s = .ok () v := by
      rw [UserView.userEnd_eq_core]
      simp only [bind, EStateM.bind, Debug.Off.spePost_idle_run s idle, hCoreRun, readSs, hss, ite_true, hSsRun]
    exact ⟨v, mkPost v hRegsV (congrArg Prod.fst hnr) (congrArg (fun p => p.2.1) hnr) (congrArg (fun p => p.2.2) hnr) hEndV⟩

/-! ## 3. `_EDSCR` Preservation on Data Abort `AArch64_TakeException` -/

private def edscrFeat (s : State) : BitVec 32 × Vector Bool 259 :=
  (s.regs.bank_BitVec_32 ._EDSCR, s.regs.FeatureImpl)

private theorem edscrFeat_of_regs {α : Type} {act : SailM α}
    (h : Preserves (fun s : State => s.regs) act) : Preserves edscrFeat act :=
  fun s => congrArg (fun r : Regs => (r.bank_BitVec_32 ._EDSCR, r.FeatureImpl)) (h s)

private theorem edscrFeat_isSecureEL2 : Preserves edscrFeat (IsSecureEL2Enabled ()) := by
  intro s; rw [IsaWitness.Std.Regime.isSecureEL2Enabled_run]; simp only [stateOf, edscrFeat]
  rw [IsaWitness.Std.Regime.isSecureEL2Enabled_regs]

private theorem edscrFeat_unknownBits (n : Nat) : Preserves edscrFeat (__UNKNOWN_bits n) := by
  intro s; unfold __UNKNOWN_bits
  simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, occLabel, PreSail.occLabel,
    PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get, get, getThe,
    MonadStateOf.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    Pure.pure, EStateM.pure, stateOf, edscrFeat]

private theorem edscrFeat_assert (b : Bool) (msg : String) : Preserves edscrFeat (ArmFull.assert b msg) := by
  intro s; cases b <;> rfl

private theorem edscrFeat_pfarSet (el : BitVec 2) (v : BitVec 64) : Preserves edscrFeat (PFAR_set el v) := by
  unfold PFAR_set
  refine bind_preserves _ _ _ ?_ (fun _ => ?_)
  · refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    exact bind_preserves _ _ _ (fun _ => rfl) (fun _ => fun _ => rfl)
  · refine bind_preserves _ _ _ (edscrFeat_assert _ _) (fun _ => ?_)
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    intro s; rfl

private theorem edscrFeat_repTailPost (except : ExceptionRecord) (target_el : BitVec 2) :
    Preserves edscrFeat (c1RepTailPost except target_el) := by
  unfold c1RepTailPost; dsimp only
  have hjp : Preserves edscrFeat (if except.pavalid = true then
      (do
        let faultaddr : (BitVec 64) := (Sail.BitVec.zeroExtend except.paddress.address 64)
        let w__10 ← (( do (HaveRME ()) ) : SailM Bool )
        let faultaddr : (BitVec 64) :=
          if (w__10 : Bool)
          then
            (let faultaddr : (BitVec 64) :=
              match except.paddress.paspace with
              | .PAS_Secure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b00#2)
              | .PAS_NonSecure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b10#2)
              | .PAS_Root => (Sail.BitVec.updateSubrange faultaddr 63 62 0b01#2)
              | .PAS_Realm => (Sail.BitVec.updateSubrange faultaddr 63 62 0b11#2)
            if ((BEq.beq except.exceptype .Exception_GPC) : Bool)
            then (Sail.BitVec.updateSubrange faultaddr 11 0 (Zeros (n := 12)))
            else faultaddr)
          else
            (BitVec.update faultaddr 63 (Bit (if ((BEq.beq except.paddress.paspace .PAS_NonSecure) : Bool) then 1#1 else 0#1)))
        (PFAR_set target_el faultaddr))
      else
      (do
        let w__14 ← (( do
          if ((← do (HavePFAR ())) : Bool) then (pure true)
          else (do (pure ((← do (HaveRME ())) && ((target_el == EL3) : Bool)))) ) : SailM Bool )
        if (w__14 : Bool)
        then (do let w__15 ← (( do (__UNKNOWN_bits 64) ) : SailM (BitVec 64) ); (PFAR_set target_el w__15))
        else (pure (())))) := by
    refine ite_preserves _ _ _ _ ?_ ?_
    · refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => edscrFeat_pfarSet target_el _)
    · refine bind_preserves _ _ _ ?_ (fun _ => ?_)
      · refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
        refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
        exact bind_preserves _ _ _ (fun _ => rfl) (fun _ => fun _ => rfl)
      · refine ite_preserves _ _ _ _ ?_ (fun _ => rfl)
        exact bind_preserves _ _ _ (edscrFeat_unknownBits 64) (fun _ => edscrFeat_pfarSet target_el _)
  refine ite_preserves _ _ _ _ ?_ ?_
  · refine bind_preserves _ _ _ ?_ (fun _ => hjp)
    refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
    refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
    refine bind_preserves _ _ _ ?_ (fun _ => ?_)
    · refine bind_preserves _ _ _ edscrFeat_isSecureEL2 (fun _ => ?_)
      refine ite_preserves _ _ _ _ ?_ (fun _ => rfl)
      exact bind_preserves _ _ _ (edscrFeat_of_regs Iesb.currentSecurity_regs) (fun _ => fun _ => rfl)
    · refine ite_preserves _ _ _ _ ?_ ?_
      · exact bind_preserves _ _ _ (fun _ => rfl) (fun _ => fun _ => rfl)
      · exact bind_preserves _ _ _ (fun _ => rfl) (fun _ => fun _ => rfl)
  · refine bind_preserves _ _ _ ?_ (fun _ => hjp)
    refine ite_preserves _ _ _ _ ?_ (fun _ => rfl)
    refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
    exact bind_preserves _ _ _ (edscrFeat_unknownBits 44) (fun _ => fun _ => rfl)

private theorem reportException_edscr (rec : ExceptionRecord) (hdata : rec.exceptype = .Exception_DataAbort) :
    Preserves edscrFeat (AArch64_ReportException rec 1#2) := by
  rw [Exception.report_split, c1_repTail_eq_far_post rec 1#2 hdata]
  have hHead : Preserves edscrFeat (Exception.repHead rec 1#2) := by
    unfold Exception.repHead
    simp only [Bind.bind]
    refine bind_preserves edscrFeat _ _ (bind_preserves edscrFeat _ _ (fun _ => rfl) fun _ _ => rfl) fun _ => ?_
    refine bind_preserves edscrFeat _ _ (bind_preserves edscrFeat _ _ (fun _ => rfl) fun _ _ => rfl) fun _ => ?_
    refine bind_preserves edscrFeat _ _ (fun s => congrArg (fun r : Regs => (r.bank_BitVec_32 ._EDSCR, r.FeatureImpl))
      (congrArg Prod.fst (Exception.ec_rmte rec.exceptype 1#2 s))) fun _ => ?_
    intro s; unfold ESR_set
    simp [EL1, PreSail.writeReg_apply, Register.ESR_EL1, Regs.ref_BitVec_64, edscrFeat, stateOf]
  have hFar : Preserves edscrFeat (FAR_set 1#2 rec.vaddress) := by
    intro s; unfold FAR_set
    simp [EL1, PreSail.writeReg_apply, Register.FAR_EL1, Regs.ref_BitVec_64, edscrFeat, stateOf]
  exact bind_preserves edscrFeat _ _ hHead fun _ => bind_preserves edscrFeat _ _ hFar fun _ =>
    edscrFeat_repTailPost rec 1#2

private theorem post5_edscr_bt_noSpe (el : BitVec 2) (r : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int) (spsr : BitVec 64) {a b : State}
    (hnoSpe : featureAt a.regs .FEAT_SPE = false)
    (hrun : Exception.post5 el r ret off false false vo spsr a = .ok () b) :
    edscrProj b = edscrProj a ∧ b.regs.__BranchTaken = true := by
  have hed := post5_edscr_noSpe el r ret off vo spsr hnoSpe hrun
  refine ⟨hed, ?_⟩
  rw [Exception.post5_split, Exception.p5R_split] at hrun
  obtain ⟨_, u1, _, hrun⟩ := Exception.bind_ok hrun
  obtain ⟨_, u2, _, hrun⟩ := Exception.bind_ok hrun
  obtain ⟨_, u3, _, hrun⟩ := Exception.bind_ok hrun
  obtain ⟨_, u4, _, hrun⟩ := Exception.bind_ok hrun
  obtain ⟨_, u5, _, hrun⟩ := Exception.bind_ok hrun
  obtain ⟨_, u6, _, hrun⟩ := Exception.bind_ok hrun
  obtain ⟨_, u7, _, hrun⟩ := Exception.bind_ok hrun
  unfold Exception.vecTail at hrun
  obtain ⟨target, u8, _, h9⟩ := Exception.bind_ok hrun
  have l32 : (BitVec.length (Sail.BitVec.extractLsb target 63 11 +++ integer_subrange vo 10 0) == 32) = false := rfl
  have l64 : (BitVec.length (Sail.BitVec.extractLsb target 63 11 +++ integer_subrange vo 10 0) == 64) = true := rfl
  have hb : (BranchType.BranchType_EXCEPTION == BranchType.BranchType_DIR ||
      (BranchType.BranchType_EXCEPTION == BranchType.BranchType_INDIR ||
        (BranchType.BranchType_EXCEPTION == BranchType.BranchType_DIRCALL ||
          (BranchType.BranchType_EXCEPTION == BranchType.BranchType_INDCALL ||
            BranchType.BranchType_EXCEPTION == BranchType.BranchType_RET)))) = false := by decide
  unfold BranchTo at h9
  simp only [Sail.BitVec.length, l32, l64, hb, Bool.and_false, Bool.false_eq_true, ite_false, ite_true,
    pure_bind, bind_assoc] at h9
  obtain ⟨_, _, _, h9⟩ := Exception.bind_ok h9
  obtain ⟨_, _, _, h9⟩ := Exception.bind_ok h9
  obtain ⟨_, _, _, h9⟩ := Exception.bind_ok h9
  obtain ⟨_, _, _, h9⟩ := Exception.bind_ok h9
  obtain ⟨_, _, _, h9⟩ := Exception.bind_ok h9
  obtain ⟨_, _, _, h9⟩ := Exception.bind_ok h9
  obtain ⟨_, _, _, h9⟩ := Exception.bind_ok h9
  obtain ⟨_, _, _, h9⟩ := Exception.bind_ok h9
  simp only [PreSail.writeReg_apply] at h9
  injection h9 with _ hbEq; subst hbEq; rfl

private theorem takeException_dataAbort_edscr_noBrbeSpe
    (rec : ExceptionRecord) (hdata : rec.exceptype = .Exception_DataAbort)
    (ret : BitVec 64) (off : Int) (s t : State)
    (hc : Exception.Iesb.EntryCtx 1#2 s) (hq : Exception.CatchQuiet s)
    (hnoBrbe : featureAt s.regs .FEAT_BRBE = false)
    (hnoSpe : featureAt s.regs .FEAT_SPE = false)
    (hrun : AArch64_TakeException 1#2 rec ret off s = .error (.User (.Error_ExceptionTaken ())) t) :
    edscrProj t = edscrProj s ∧ t.regs.__BranchTaken = true := by
  have hnot_sve : Loc.bBitVec_32 ._EDSCR ∉ Exception.sveFp := by decide
  have hnot_save : Loc.bBitVec_32 ._EDSCR ∉ Exception.saveFootprint 1#2 := by decide
  obtain ⟨s2, u, w, hr, hm, hs, same⟩ :=
    Exception.Iesb.takeException_segment 1#2 rec ret off s t hc hq (.Error_ExceptionTaken ()) hrun
  have path : Exception.EntrySeg2 1#2 rec ret off s (.Error_ExceptionTaken ()) w := ⟨s2, u, hr, hm, hs⟩
  obtain ⟨s2', u', vo, u3, spsr, u3', rec', u4, u5, u6, hs2', hu', hu3, hu3', hrec', h4, h5, h6, hw6, -, -⟩ :=
    Exception.takeException_cuts_of_segment 1#2 rec ret off s hc hq (.Error_ExceptionTaken ()) w path
  have hrecEq : rec' = rec := by
    rw [hrec']; unfold Exception.entryExc
    simp only [show (1#2 == 3#2) = false from rfl, Bool.and_false, Bool.false_eq_true, ite_false]
  rw [hrecEq] at h4 h5 h6
  have htregs : t.regs = u6.regs := (congrArg Prod.fst same).trans hw6
  have hed3 : u3'.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR ∧ u3'.regs.FeatureImpl = s.regs.FeatureImpl := by
    have h1 := edscrProj_of_restore hnot_sve (Exception.mz_sve 1#2) s2'
    rw [hu'] at h1
    have hfeat : u'.regs.FeatureImpl = s2'.regs.FeatureImpl := by
      have hf := congrArg (fun r : Regs => r.FeatureImpl) (Exception.mz_sve 1#2 s2')
      rw [hu'] at hf
      have hf' := hf; simp only [stateOf] at hf'
      rwa [restore_featureImpl _ (by decide), restore_featureImpl _ (by decide)] at hf'
    have h1' : u'.regs.bank_BitVec_32 ._EDSCR = s2'.regs.bank_BitVec_32 ._EDSCR := h1
    have h2 : s2'.regs = s.regs := hs2'
    have h3 : u3.regs = u'.regs := by
      have hv := Exception.voBlock_regs 1#2 off u'; rw [hu3] at hv; exact hv
    have h4' : u3'.regs = u3.regs := by
      have hs' := Exception.spsrBlock_regs 1#2 rec u3; rw [hu3'] at hs'; exact hs'
    exact ⟨by rw [h4', h3, h1', h2], by rw [h4', h3, hfeat, h2]⟩
  rw [Exception.seg4pre_split] at h4
  obtain ⟨_, u4a, hrp, hbr⟩ := Exception.bind_ok h4
  have hrp' : AArch64_ReportException rec 1#2 u3' = .ok () u4a := by
    unfold Exception.seg4rep at hrp
    have hcond : (!((rec.exceptype == .Exception_IRQ) || (rec.exceptype == .Exception_FIQ))) = true := by
      rw [hdata]; rfl
    rw [hcond] at hrp; simpa only [ite_true] using hrp
  have hed4a : u4a.regs.bank_BitVec_32 ._EDSCR = u3'.regs.bank_BitVec_32 ._EDSCR ∧
      u4a.regs.FeatureImpl = u3'.regs.FeatureImpl := by
    have hp := reportException_edscr rec hdata u3'
    rw [hrp'] at hp; exact Prod.mk.inj hp
  have hu4 : u4 = u4a := by
    unfold Exception.seg4brbe at hbr
    simp only [Bind.bind, EStateM.bind, HaveBRBExt, Exception.isFeatureImplemented_run] at hbr
    have hnb : featureAt u4a.regs .FEAT_BRBE = false := by
      unfold featureAt; rw [hed4a.2, hed3.2]; exact hnoBrbe
    rw [hnb] at hbr
    simp only [Bool.false_eq_true, ite_false, pure, EStateM.pure] at hbr
    injection hbr with _ h; exact h.symm
  rw [hu4] at h5
  have h5ed : edscrProj u5 = edscrProj u4a := by
    have hp := edscrProj_of_restore hnot_save (Exception.head5_save 1#2 (by decide) rec ret off false vo spsr) u4a
    rw [h5] at hp; exact hp
  have h5feat : u5.regs.FeatureImpl = u4a.regs.FeatureImpl := by
    have hf := congrArg (fun r : Regs => r.FeatureImpl)
      (Exception.head5_save 1#2 (by decide) rec ret off false vo spsr u4a)
    rw [h5] at hf
    have hf' := hf; simp only [stateOf] at hf'
    rwa [restore_featureImpl _ (by decide), restore_featureImpl _ (by decide)] at hf'
  have h6ed := post5_edscr_bt_noSpe 1#2 rec ret off vo spsr
    (by unfold featureAt; rw [h5feat, hed4a.2, hed3.2]; exact hnoSpe) h6
  refine ⟨?_, by rw [htregs]; exact h6ed.2⟩
  change t.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR
  rw [htregs]
  exact h6ed.1.trans (h5ed.trans (hed4a.1.trans hed3.1))

/-! ## 4. Receipt Transport Across Single `Register.SEE` Write -/

private theorem restore_self (fp : Footprint) (r : Regs) : fp.restore r r = r := by
  induction fp with
  | nil => rfl
  | cons l ls ih =>
    simp only [Footprint.restore, List.foldl_cons, copy_self]
    exact ih

private theorem copy_see_comm (l : Loc) (hne : l ≠ .bInt .SEE) (v : Int) (s r : Regs) :
    l.copy (Register.SEE.set v s) r = l.copy s r := by
  cases l with
  | bInt k =>
    have hk : k ≠ .SEE := fun h => hne (h ▸ rfl)
    simp [Loc.copy, Register.SEE, Regs.ref_Int, RegMap.set, hk]
  | gpr i => rfl
  | z i => rfl
  | p i => rfl
  | field f => cases f <;> rfl
  | pstate p => cases p <;> rfl
  | _ => rfl

private theorem restore_see_source (fp : Footprint) (hnot : Loc.bInt .SEE ∉ fp) (v : Int) (s r : Regs) :
    fp.restore (Register.SEE.set v s) r = fp.restore s r := by
  induction fp generalizing r with
  | nil => rfl
  | cons l ls ih =>
    have hne : l ≠ .bInt .SEE := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : Loc.bInt .SEE ∉ ls := fun h => hnot (List.mem_cons_of_mem l h)
    simp only [Footprint.restore, List.foldl_cons, copy_see_comm l hne]
    exact ih hnot' _

private theorem restore_append (a b : Footprint) (D r : Regs) :
    (a ++ b).restore D r = b.restore D (a.restore D r) :=
  List.foldl_append

private theorem copy_see_absorb (l : Loc) (v : Int) (s : Regs) :
    l.copy s (Register.SEE.set v s) = if l = .bInt .SEE then s else Register.SEE.set v s := by
  cases l with
  | bInt k =>
    by_cases hk : k = .SEE
    · subst hk
      simp only [ite_true, Loc.copy, Register.SEE, Regs.ref_Int]
      cases s; simp [regmap_set_set, regmap_set_self]
    · have hne : (Loc.bInt k) ≠ .bInt .SEE := fun h => hk (by injection h)
      simp only [hne, ite_false, Loc.copy, Register.SEE, Regs.ref_Int]
      cases s with
      | mk =>
        congr 1; funext x; simp only [RegMap.set]
        by_cases h1 : x = k <;> by_cases h2 : x = .SEE <;> simp_all
  | gpr i =>
    have hne : (Loc.gpr i) ≠ .bInt .SEE := fun h => by cases h
    simp only [hne, ite_false, Loc.copy, Register.SEE]
    cases s; simp [Vector.set_getElem_self]
  | z i =>
    have hne : (Loc.z i) ≠ .bInt .SEE := fun h => by cases h
    simp only [hne, ite_false, Loc.copy, Register.SEE]
    cases s; simp [Vector.set_getElem_self]
  | p i =>
    have hne : (Loc.p i) ≠ .bInt .SEE := fun h => by cases h
    simp only [hne, ite_false, Loc.copy]
    cases s; simp [Vector.set_getElem_self]
  | field f =>
    have hne : (Loc.field f) ≠ .bInt .SEE := fun h => by cases h
    simp only [hne, ite_false, Loc.copy, Register.SEE, Regs.ref_Int]
    cases f <;> cases s <;> rfl
  | nzcv =>
    have hne : Loc.nzcv ≠ .bInt .SEE := fun h => by cases h
    simp only [hne, ite_false, Loc.copy, Register.SEE]
    rfl
  | vlow i =>
    have hne : (Loc.vlow i) ≠ .bInt .SEE := fun h => by cases h
    have hb : ∀ (x m : BitVec 2048), (x &&& ~~~m) ||| (x &&& m) = x := by
      intro x m; apply BitVec.eq_of_getElem_eq; intro j hj
      simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
      cases x[j] <;> cases m[j] <;> rfl
    have key : ∀ (dst src : Regs), src._Z = dst._Z → (Loc.vlow i).copy src dst = dst := by
      intro dst src h
      (simp only [Loc.copy, h, hb, Fin.getElem_fin, Vector.set_getElem_self]) <;> rfl
    simp only [hne, ite_false]
    exact key _ _ rfl
  | pstate p =>
    have hne : (Loc.pstate p) ≠ .bInt .SEE := fun h => by cases h
    simp only [hne, ite_false, Loc.copy, Register.SEE, Regs.ref_Int]
    cases p <;> cases s <;> rfl
  | bBitVec_64 k | bBitVec_32 k | bBitVec_16 k | bBitVec_8 k | bBitVec_4 k | bBitVec_2 k
  | bBitVec_1 k | bBitVec_56 k | bBitVec_128 k | bBool k
  | bVector_BitVec_32_16 k | bVector_BitVec_32_4 k | bVector_BitVec_64_32 k
  | bVector_BitVec_64_16 k | bVector_BitVec_64_4 k | bVector_BitVec_32_31 k
  | bVector_Bool_32 k | bVector_BitVec_64_64 k | bOption_InterruptID k
  | bVector_BitVec_64_7 k | bSignal k =>
    simp only [reduceCtorEq, ite_false, Loc.copy, Register.SEE, Regs.ref_Int]
    cases s; simp [regmap_set_self]

private theorem restore_see_mem (extra : Footprint) (hmem : Loc.bInt .SEE ∈ extra) (v : Int) (s : Regs) :
    extra.restore s (Register.SEE.set v s) = s := by
  induction extra with
  | nil => cases hmem
  | cons l ls ih =>
    simp only [Footprint.restore, List.foldl_cons, copy_see_absorb]
    by_cases h : l = .bInt .SEE
    · simp only [h, ite_true]; exact restore_self ls s
    · simp only [h, ite_false]
      exact ih (by rcases List.mem_cons.1 hmem with rfl | hm; exact absurd rfl h; exact hm)

private theorem entryQ_reads_dataAbort_of_see {q : Exception.EntryQ} {rec : ExceptionRecord}
    {s entry : State} {see : Int}
    (_hrec : rec.exceptype = .Exception_DataAbort)
    (ha64 : s.regs.PSTATE.nRW = 0#1)
    (_hel0 : s.regs.PSTATE.EL = 0#2)
    (hsee : entry.regs = Register.SEE.set see s.regs)
    (h : q.Reads 1#2 rec 0 entry) : q.Reads 1#2 rec 0 s := by
  obtain ⟨hpsr, hbti, hpan, huao, hssbs, hmte, hgcs, hsctlr, hvbar, hnv2, hec, hpc, hnva, hlo, hexl, hnmi, hpanSet⟩ := h
  have hp : entry.regs.PSTATE = s.regs.PSTATE := by rw [hsee]; rfl
  have hfi : entry.regs.FeatureImpl = s.regs.FeatureImpl := by rw [hsee]; rfl
  have h64eq : entry.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 := by rw [hsee]; rfl
  have hfeat : ∀ (fn : Unit → SailM Bool) (ft : Feature),
      (∀ st : State, fn () st = .ok (featureAt st.regs ft) st) →
      ∀ b, Exception.Query (fn ()) entry b → Exception.Query (fn ()) s b := by
    intro fn ft hrun b hq
    unfold Exception.Query at hq ⊢
    rw [hrun entry] at hq; injection hq with hb _
    rw [hrun s]; congr 1
    have hfe : featureAt entry.regs ft = featureAt s.regs ft := by unfold featureAt; rw [hfi]
    rw [← hfe, hb]
  have hpsrS : Exception.Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s q.psr :=
    Exception.savedPsr_query_congr entry s hp hfi ha64 hpsr
  have hsctlrS : Exception.QueryD (SCTLR_read 1#2) s q.sctlr := by
    obtain ⟨t, ht, _⟩ := hsctlr
    have h1 := Exception.sctlr_entry_run 1#2 entry (by decide)
    have h2 := Exception.sctlr_entry_run 1#2 s (by decide)
    rw [h1] at ht; injection ht with hval _
    have hval' : Exception.entrySctlr 1#2 s.regs = q.sctlr := by
      change s.regs.bank_BitVec_64 .SCTLR_EL1 = q.sctlr
      rw [← h64eq]; exact hval
    exact ⟨bumpState 667 s, by rw [← hval']; exact h2, rfl, rfl, rfl, rfl⟩
  have hvbarS : Exception.QueryD (VBAR_read 1#2) s q.vbar := by
    obtain ⟨t, ht, _⟩ := hvbar
    have hrun : ∀ st : State, VBAR_read 1#2 st = .ok (st.regs.bank_BitVec_64 .VBAR_EL1) (bumpState 706 st) := by
      intro st; unfold VBAR_read
      simp only [EL1, beq_self_eq_true, ite_true, Bind.bind, EStateM.bind, occLabel_run,
        PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get, get, getThe, MonadStateOf.get,
        PreSail.readReg_apply, Register.VBAR_EL1, Regs.ref_BitVec_64, pure, EStateM.pure, bumpState]
    rw [hrun entry] at ht; injection ht with hval _
    exact ⟨bumpState 706 s, by rw [← hval, h64eq]; exact hrun s, rfl, rfl, rfl, rfl⟩
  have hcfgEq : Exception.cfg entry = Exception.cfg s := by
    unfold Exception.cfg; rw [hsee]; rfl
  have hcfgView : Exception.cfg (Exception.entryView 1#2 entry) = Exception.cfg (Exception.entryView 1#2 s) := by
    unfold Exception.cfg Exception.entryView; rw [hsee]; rfl
  have hpcS : Exception.QueryD (AArch64_BranchAddr (Exception.vectorAddr q 1#2 s.regs.PSTATE 0) 1#2)
      (Exception.entryView 1#2 s) q.pc := by
    rw [← hp]
    obtain ⟨t, ht, _⟩ := hpc
    have hba : Exception.baR (Exception.entryView 1#2 entry) = Exception.baR (Exception.entryView 1#2 s) := by
      unfold Exception.baR Exception.entryView; rw [hsee]; rfl
    exact Exception.queryD_transfer _ (Exception.branchAddr_rmte _ 1#2) (Exception.entryView 1#2 entry)
      (Exception.entryView 1#2 s) q.pc t (Exception.branchAddr_congr _ 1#2 (by decide) _ _ hba) ht
  have hecS : Exception.reports rec = true →
      Exception.QueryD (AArch64_ExceptionClass (Exception.entryExc 1#2 rec q.nv2).exceptype 1#2) s (q.ec, q.il) := by
    intro hrep
    obtain ⟨t, ht, _⟩ := hec hrep
    exact Exception.queryD_transfer _ (Exception.ec_rmte _ 1#2) entry s (q.ec, q.il) t
      (by apply Exception.ec_congr _ 1#2 entry s <;> simp [hsee, Register.SEE, Regs.ref_Int]) ht
  unfold Exception.EntryQ.Reads
  refine ⟨hpsrS,
    hfeat HaveBTIExt .FEAT_BTI (fun st => by rw [HaveBTIExt, feature_run]) _ hbti,
    hfeat HavePANExt .FEAT_PAN (fun st => by rw [HavePANExt, feature_run]) _ hpan,
    hfeat HaveUAOExt .FEAT_UAO (fun st => by rw [HaveUAOExt, feature_run]) _ huao,
    hfeat HaveSSBSExt .FEAT_SSBS (fun st => by rw [HaveSSBSExt, feature_run]) _ hssbs,
    hfeat HaveMTEExt .FEAT_MTE (fun st => by rw [HaveMTEExt, feature_run]) _ hmte,
    hfeat HaveGCS .FEAT_GCS (fun st => by rw [HaveGCS, feature_run]) _ hgcs,
    hsctlrS, hvbarS,
    hfeat HaveNV2Ext .FEAT_NV2 (fun st => by rw [HaveNV2Ext, feature_run]) _ hnv2,
    hecS, hpcS,
    (by obtain ⟨t, ht, _⟩ := hnva; exact Exception.nva_queryD 1#2 entry s hcfgEq q.nvAdj t ht),
    (fun hlt => by obtain ⟨t, ht, _⟩ := hlo (by rw [hp]; exact hlt); exact Exception.lo32_queryD 1#2 entry s hcfgEq q.lower32 t ht),
    (fun hgc heq => by obtain ⟨t, ht, _⟩ := hexl hgc (by rw [hp]; exact heq); exact Exception.exl_queryD entry s hcfgEq q.exlocken t ht),
    (by obtain ⟨t, ht, _⟩ := hnmi; exact Exception.nmi_queryD 1#2 _ _ hcfgView q.nmi t ht),
    (by obtain ⟨t, ht, _⟩ := hpanSet; exact Exception.pan_queryD _ _ hcfgView q.panSet t ht)⟩

/-! ## 5. Main Theorem: `s3_exc_sync_taken_sat` -/

/-- Satisfiability witness for the synchronous-taken exception branch of signed S3
(`SyncEntry.taken` / `CycleExc` / `CycleOutcome` / `S3Conclusion`), via 64-bit `LDR` data abort. -/
theorem s3_exc_sync_taken_sat (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      UserReadyCycle s ∧
      s.regs.PSTATE.SS = 0#1 ∧
      UserView.ifetchAcc s = some acc ∧
      FetchTranslationOutcome s s.regs._PC c acc ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f →
            (inv f).isSome = true) ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none) ∧
      S3Conclusion real inv s c acc ∧
      ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
        SyncEntry real inv s t .dataAbort := by
  let x : LdrImmU.Fields := witLdrFields
  let s : State := witStateLdr
  let c : Translate.Cfg := witLdrDataCfg
  have hx64 : x.v = 1#1 := rfl
  have hxRn : x.Rn ≠ 31#5 := by decide
  have hready : UserReadyCycle s := witStateLdr_userReadyCycle
  have hbtt : UserView.BttNotReset s.regs := fun h => by cases h
  have hscope : UserView.FetchScope s := witLdr_fetchScope
  have hns : UserView.NonSecureCycle s.regs := witRegsLdr_nonSecure
  have hnoBti : s.regs.PSTATE.BTYPE = 0#2 := rfl
  have hword : UserView.fetchWord? s s.regs._PC = some (LdrImmU.encode x) := witLdr_fetchWord
  have hnoInt := witLdr_noPendingInt
  have hsyncCfg : UserView.CycleSynchronousEntryConfig s.regs := witRegsLdr_syncCfg
  have hLse2 : featureAt s.regs .FEAT_LSE2 = true := witRegsLdr_feat_lse2
  have hNoMte2 : featureAt s.regs .FEAT_MTE2 = false :=
    witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hNoNv2 : featureAt s.regs .FEAT_NV2 = false :=
    witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hvaConcrete : rd64 x.Rn s.regs + LdrImmU.offset x = 0x40000000#64 := by
    unfold rd64 x witLdrFields s witStateLdr witRegsLdr witLdrGpr LdrImmU.offset; decide
  have hAligned : IsAligned__1 (rd64 x.Rn s.regs + LdrImmU.offset x) 8 = true := by
    rw [hvaConcrete]; decide
  have hDataCfg : Translate.cfgAt s (rd64 x.Rn s.regs + LdrImmU.offset x) = some c := by
    rw [hvaConcrete]; exact witLdrCfg_data_eq
  have hDataS1 : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) s = some true := by
    decide +kernel
  have hDataWalkMem : ∀ pa ∈ (c.walkFrom (Translate.memOf s) (rd64 x.Rn s.regs + LdrImmU.offset x) 4 c.startLevel c.tableBase0 {}).1,
      (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧ ∀ i < 8, (s.mem[pa + i]?).isSome := by
    rw [hvaConcrete, show Translate.memOf s = fun a => (lookupEntries witLdrEntries a).getD 0#8 from memOf_witLdr]
    have hreads : (witLdrDataCfg.walkFrom (fun a => (lookupEntries witLdrEntries a).getD 0#8)
        0x40000000#64 4 witLdrDataCfg.startLevel witLdrDataCfg.tableBase0 {}).1 = [0, 0x2008] := by decide +kernel
    rw [hreads]; intro pa hpa
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpa
    rcases hpa with rfl | rfl <;>
    · refine ⟨fun i hi => by match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide, by decide, fun i hi => ?_⟩
      show ((insertEntries witLdrEntries ∅)[_ + i]?).isSome = true
      rw [insertEntries_getElem?_empty]
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
  have hFetchNoUpd : ∀ c0 pa u, Translate.cfgAt s s.regs._PC = some c0 →
      Translate.okResult (Translate.translate c0 (Translate.memOf s) UserView.fetchAccess s.regs._PC) = some (pa, u) →
      u = none := by
    intro c0 pa u hc0 hok
    have hcEq : c0 = witLdrCfg := Option.some.inj (hc0.symm.trans witLdrCfg_eq)
    subst hcEq; rw [show Translate.memOf s = fun a => (lookupEntries witLdrEntries a).getD 0#8 from memOf_witLdr] at hok
    have htr : isOkPaNone 0x4000 (okResult (translate witLdrCfg
        (fun a => (lookupEntries witLdrEntries a).getD 0#8) fetchAccess 0x4000#64)) = true := by decide +kernel
    have hok' := eq_of_isOkPaNone htr
    change okResult (translate witLdrCfg (fun a => (lookupEntries witLdrEntries a).getD 0#8)
      fetchAccess 0x4000#64) = some (pa, u) at hok
    rw [hok'] at hok; injection hok with hpair; exact (Prod.mk.inj hpair).2.symm
  have hWalkFault : (c.epd || c.vaOutOfRange { write := false, read := true, fetch := false, aligned := true }
        (rd64 x.Rn s.regs + LdrImmU.offset x) || c.e0pd) = true ∨
      ∃ k l, (c.walkFrom (Translate.memOf s) (rd64 x.Rn s.regs + LdrImmU.offset x) 4 c.startLevel c.tableBase0 {}).2 =
        .error (k, l) := by
    rw [hvaConcrete]; exact Or.inr ⟨.translation, 1, witLdr_walkFault⟩
  let va := rd64 x.Rn s.regs + LdrImmU.offset x
  -- 1. Prefix: s → s0 → s1 → sPref → sAddr
  have hStepInit : UserView.StepReady s := userReadyCycle_to_stepReady hready hbtt
  obtain ⟨req, drawn, s0, s1, sPref, sAddr, hDraws, hPend, hPref, hAddr,
    hStepAddr, hScopeAddr, hReadyAddr, hPcAddr, hPsAddr, hFiAddr, hScrAddr,
    hItAddr, hSsAddr, hMemAddr, hCfgAddr, hWordAddr⟩ :=
    prefix_chain s hready hbtt hscope hnoInt
  have hSame1 : Same s s1 := takePending_false_same hStepInit.user.aarch64 (cycleDraws_state hDraws ▸ hPend)
  have hStep1 := (takePending_false_ready hStepInit hscope (cycleDraws_state hDraws ▸ hPend)).1
  have hScope1 := (takePending_false_ready hStepInit hscope (cycleDraws_state hDraws ▸ hPend)).2
  have hPrefEq := CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hPref
  have hAddrEq : sAddr = { sPref with regs := { sPref.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } := by
    have hr := userFetchAddr_run sPref (CyclePrefix.userPrefix_ready hStep1 hScope1 hPref).1.user.aarch64
    rw [hAddr] at hr; exact (EStateM.Result.ok.inj hr).2
  have hGprAddr : sAddr.regs.gpr = s.regs.gpr := by
    rw [hAddrEq, hPrefEq]; change s1.regs.gpr = s.regs.gpr; exact congrArg Regs.gpr hSame1.1
  have h64Addr : sAddr.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 := by
    rw [hAddrEq, hPrefEq]; change s1.regs.bank_BitVec_64 = s.regs.bank_BitVec_64; exact congrArg Regs.bank_BitVec_64 hSame1.1
  have hIntAddr : sAddr.regs.bank_Int = s.regs.bank_Int := by
    rw [hAddrEq, hPrefEq]; change s1.regs.bank_Int = s.regs.bank_Int; exact congrArg Regs.bank_Int hSame1.1
  -- 2. S4 mapped fetch: sAddr → sFetch
  have hWordAtAddr : UserView.fetchWord? sAddr sAddr.regs._PC = some (LdrImmU.encode x) := by
    rw [hPcAddr, hWordAddr]; exact hword
  obtain ⟨sFetch, cFetch, paFetch, uFetch, hFetch, hCfgFetch, hOkFetch, hFetchRegs, hFetchMemUpd, _⟩ :=
    s4_fetchInstr_mapped sAddr hScopeAddr (LdrImmU.encode x) hWordAtAddr
  have hUFetchNone : uFetch = none := by
    have hcfgS : Translate.cfgAt s s.regs._PC = some cFetch := by rw [← hCfgAddr, ← hPcAddr]; exact hCfgFetch
    have hmemS : Translate.memOf sAddr = Translate.memOf s := by unfold Translate.memOf; rw [hMemAddr]
    rw [hmemS, hPcAddr] at hOkFetch
    exact hFetchNoUpd cFetch paFetch uFetch hcfgS hOkFetch
  have hFetchMem : sFetch.mem = sAddr.mem := by rw [hFetchMemUpd, hUFetchNone]; rfl
  have hStepFetch : UserView.StepReady sFetch := by
    obtain ⟨t', hF', hSt', _⟩ :=
      CycleExecuteFrames.fetch_success_ready_config sAddr hStepAddr hScopeAddr (LdrImmU.encode x) hWordAtAddr
    have hteq : t' = sFetch := (EStateM.Result.ok.inj (hF'.symm.trans hFetch)).2
    rwa [← hteq]
  have hReadyFetch : UserReadyCycle sFetch := by
    have h64 : sFetch.regs.bank_BitVec_64 = sAddr.regs.bank_BitVec_64 := by rw [hFetchRegs]; rfl
    have h32 : sFetch.regs.bank_BitVec_32 = sAddr.regs.bank_BitVec_32 := by rw [hFetchRegs]; rfl
    have hInt : sFetch.regs.bank_Int = sAddr.regs.bank_Int := by rw [hFetchRegs]; rfl
    have hFi : sFetch.regs.FeatureImpl = sAddr.regs.FeatureImpl := by rw [hFetchRegs]; rfl
    have hTs : sFetch.regs.TSTATE = sAddr.regs.TSTATE := by rw [hFetchRegs]; rfl
    have hSpe : sFetch.regs.bank_Bool .SPESampleInFlight = sAddr.regs.bank_Bool .SPESampleInFlight := by
      rw [hFetchRegs]; simp [fetchRegs, Register.InGuardedPage, Register.__InstructionStep,
        Register.BTypeCompatible, Regs.ref_Bool, RegMap.set]
    have hKerFetch : KernelMaintainedCfg sFetch.regs := by
      refine ⟨?_, ?_, mair_congr hFi (by rw [h64]) (by rw [h64]) (by rw [h64]) hReadyAddr.cfg.software.mair,
        EL0E0pd1.congr64 hFi h64 (by rw [h32]) hReadyAddr.cfg.software.e0pd1⟩
      · intro a ha
        have hold := hReadyAddr.cfg.software.atoms a ha
        simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simpa [Atom.holds, h32, h64, hSpe] using hold
      · rcases hReadyAddr.cfg.software.edscrNonDebug with h1 | h2
        · exact Or.inl (by simpa [Atom.holds, h32] using h1)
        · exact Or.inr (by simpa [Atom.holds, h32] using h2)
    exact {
      el0 := hStepFetch.user.el0
      aarch64 := hStepFetch.user.aarch64
      aa64el0 := hStepFetch.user.aa64el0
      noAArch32Above := hStepFetch.user.noAArch32Above
      implementationParameters := by
        have hfeat : ∀ f, featureAt sFetch.regs f = featureAt sAddr.regs f := fun f => by simp [featureAt, hFi]
        have hsve : sFetch.regs.bank_Int .__max_implemented_sveveclen = sAddr.regs.bank_Int .__max_implemented_sveveclen :=
          congrFun hInt .__max_implemented_sveveclen
        have hsme : sFetch.regs.bank_Int .__max_implemented_smeveclen = sAddr.regs.bank_Int .__max_implemented_smeveclen :=
          congrFun hInt .__max_implemented_smeveclen
        simpa [ImplementationParametersWellFormed, maximumNonStreamingVectorLength,
          Register.__max_implemented_sveveclen, Register.__max_implemented_smeveclen,
          Regs.ref_Int, hsve, hsme, hfeat] using hReadyAddr.implementationParameters
      securityEncoding := hStepFetch.user.securityEncoding
      census := censusReady_of_fields hFi hInt (by rw [h64]) (by rw [h64]) (by rw [h64])
        (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64])
        (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) hReadyAddr.census
      seeClean := by rw [show Register.SEE.get sFetch.regs = Register.SEE.get sAddr.regs from by rw [hFetchRegs]; rfl]; exact hReadyAddr.seeClean
      noTx := by
        have hfeat : featureAt sFetch.regs .FEAT_TME = featureAt sAddr.regs .FEAT_TME := by simp [featureAt, hFi]
        rw [hfeat, hTs]; exact hReadyAddr.noTx
      cfg := {
        software := hKerFetch
        debugOff := hStepFetch.off
        catchQuiet := by unfold IsaWitness.Std.Exception.CatchQuiet; rw [h64]; exact hReadyAddr.cfg.catchQuiet
        cycleReady := hStepFetch.cycle
      }
    }
  -- 3. userMid: sFetch → sMid
  have hItFetch : Register.ShouldAdvanceIT.get sFetch.regs = false := by rw [hFetchRegs]; exact hItAddr
  have hSsFetch : Register.ShouldAdvanceSS.get sFetch.regs = true := by rw [hFetchRegs]; exact hSsAddr
  obtain ⟨sMid, hMid, hStepMid, hReadyMid, hPcMid, hPsMid, hFiMid, hScrMid,
    hEncMid, hBtMid, hItMid, hSsMid⟩ :=
    userMid_chain sFetch (LdrImmU.encode x) hStepFetch hReadyFetch hItFetch hSsFetch
  have hV1Data := (Translate.Proof.cfgAt_facts hDataCfg).choose_spec.v1
  have hS1Same : ∀ {u v : State}, v.regs = u.regs →
      Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) v =
      Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) u := fun {u v} hr =>
    Translate.Proof.runVal_same_regs (Translate.Proof.s1en_det c.regime hV1Data .AccessType_GPR u) hr
  have hMidFrame : sMid.mem = s.mem ∧ sMid.regs.gpr = s.regs.gpr ∧
      (∀ k ∈ ([.SCR_EL3, .SCTLR_EL1, .SCTLR_EL2, .SCTLR_EL3, .HCR_EL2] : List Bank_BitVec_64),
        sMid.regs.bank_BitVec_64 k = s.regs.bank_BitVec_64 k) ∧
      sMid.regs.bank_Int .__supported_pa_size = s.regs.bank_Int .__supported_pa_size ∧
      Translate.cfgAt sMid va = Translate.cfgAt sFetch va ∧
      Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sMid =
        Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sFetch := by
    have emulator : __CheckForEmulatorTermination .__A64 (LdrImmU.encode x) sFetch = .ok () sFetch := by
      have off : (readReg Register.__emulator_termination_opcode : SailM (Option (BitVec 32))) sFetch = .ok none sFetch := by
        change EStateM.Result.ok (Register.__emulator_termination_opcode.get sFetch.regs) sFetch = _
        rw [show Register.__emulator_termination_opcode.get sFetch.regs = none from hStepFetch.cycle.emulatorOff]
      simp only [__CheckForEmulatorTermination, bind, EStateM.bind, off, pure, EStateM.pure]
    obtain ⟨a, hPmu, hMemA, hTagsA, hEvA, _, hRestA⟩ :=
      Debug.Off.pmu_quiet sFetch hStepFetch.off hStepFetch.user PMU_EVENT_INST_SPEC
    have hDbgA := success_projection CycleExecuteFrames.readinessDebug _
      (pmu_readinessDebug PMU_EVENT_INST_SPEC) sFetch a () hPmu
    have hStepA := stepReady_of_quiet hStepFetch hMemA hTagsA hEvA hRestA hDbgA
    have hPatchA : bookkeepingReg.set a.regs sFetch.regs = a.regs :=
      CycleExecuteFrames.ambientPatch hRestA (congrArg Prod.fst hDbgA)
        (congrArg (fun q => q.2.1) hDbgA) (congrArg (fun q => q.2.2) hDbgA)
    let aFlags : State := CycleExecuteFrames.midFlags a
    have hEqFlags : W bookkeepingReg aFlags.regs a = aFlags := c1_midFlags_book a
    have hPatchAF : bookkeepingReg.set aFlags.regs a.regs = aFlags.regs := congrArg (fun u : State => u.regs) hEqFlags
    have hStepFlags : StepReady aFlags := by rw [← hEqFlags]; exact stepReady_bookkeeping _ _ hStepA
    obtain ⟨cond, hCond⟩ := CycleExecuteFrames.defaultCondition aFlags .__A64
    let b : State := bumpState 7631 aFlags
    have hStepB : StepReady b := stepReady_of_same (s := aFlags) (t := b) ⟨rfl, rfl, rfl, rfl⟩ hStepFlags
    let bRec : State := CycleExecuteFrames.recordInstr b .__A64 (LdrImmU.encode x) cond
    have hEqRec : W bookkeepingReg bRec.regs b = bRec := by
      simp [W, bookkeepingReg, bRec, CycleExecuteFrames.recordInstr,
        Register.__currentCond, Register.__ThisInstr, Register.__ThisInstrEnc,
        Regs.ref_BitVec_4, Regs.ref_BitVec_32, UserView.LocAlg.regmap_set_self]
    have hPatchBR : bookkeepingReg.set bRec.regs b.regs = bRec.regs := congrArg (fun u : State => u.regs) hEqRec
    have hStepRec : StepReady bRec := by rw [← hEqRec]; exact stepReady_bookkeeping _ _ hStepB
    obtain ⟨sMid', hSpe, hMemM, _, _, _, hRestM⟩ := Debug.Off.spePre_quiet bRec hStepRec.off
    have hDbgM := success_projection CycleExecuteFrames.readinessDebug _
      (CycleExecuteFrames.spePre_readinessDebug ()) bRec sMid' () hSpe
    have hPatchM : bookkeepingReg.set sMid'.regs bRec.regs = sMid'.regs :=
      CycleExecuteFrames.ambientPatch hRestM (congrArg Prod.fst hDbgM)
        (congrArg (fun q => q.2.1) hDbgM) (congrArg (fun q => q.2.2) hDbgM)
    have hMid' : userMid .__A64 (LdrImmU.encode x) sFetch = .ok () sMid' := by
      unfold userMid
      simp only [bind, EStateM.bind, emulator, hPmu]
      change ((__DefaultCond .__A64 >>= fun c =>
        __SetThisInstrDetails .__A64 (LdrImmU.encode x) c >>= fun _ => SPEPreExecution ()) aFlags) = _
      simp only [bind, EStateM.bind, hCond]
      have hDet : __SetThisInstrDetails .__A64 (LdrImmU.encode x) cond b = .ok () bRec := rfl
      rw [hDet]
      exact hSpe
    have hEqM : sMid = sMid' := (EStateM.Result.ok.inj (hMid.symm.trans hMid')).2
    subst hEqM
    have hBookStep : ∀ (u v : State), bookkeepingReg.set v.regs u.regs = v.regs →
        v.regs.gpr = u.regs.gpr ∧
        (∀ k ∈ ([.SCR_EL3, .SCTLR_EL1, .SCTLR_EL2, .SCTLR_EL3, .HCR_EL2] : List Bank_BitVec_64),
          v.regs.bank_BitVec_64 k = u.regs.bank_BitVec_64 k) ∧
        v.regs.bank_Int .__supported_pa_size = u.regs.bank_Int .__supported_pa_size ∧
        Translate.cfgAt v va = Translate.cfgAt u va ∧
        Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) v =
          Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) u := by
      intro u v hPatch
      refine ⟨by rw [← hPatch]; rfl, ?_, by rw [← hPatch]; rfl, ?_, ?_⟩
      · intro k hk
        rw [← hPatch]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl <;>
          simp [bookkeepingReg, RegMap.set]
      · rw [cfgAt_regs_only (W bookkeepingReg v.regs u) v va hPatch.symm, BookScope.cfgAt_Book]
      · rw [hS1Same (u := W bookkeepingReg v.regs u) (v := v) hPatch.symm]
        exact FetchCongr.runVal_write ((CycleExecuteFrames.BookKeep.iff _).1
          (_root_.BookScopeAuto.ArmFull.Functions.AArch64_S1Enabled _ _)) v.regs u
    have hA := hBookStep sFetch a hPatchA
    have hAF := hBookStep a aFlags hPatchAF
    have hBR := hBookStep b bRec hPatchBR
    have hM := hBookStep bRec sMid hPatchM
    have hCfgB : Translate.cfgAt b va = Translate.cfgAt aFlags va := cfgAt_regs_only aFlags b va rfl
    have hS1B : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) b =
        Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) aFlags := hS1Same rfl
    refine ⟨hMemM.trans (hMemA.trans (hFetchMem.trans hMemAddr)),
      hM.1.trans (hBR.1.trans (hAF.1.trans (hA.1.trans (by rw [hFetchRegs]; exact hGprAddr)))),
      fun k hk => (hM.2.1 k hk).trans ((hBR.2.1 k hk).trans ((hAF.2.1 k hk).trans
        ((hA.2.1 k hk).trans (by rw [hFetchRegs]; exact congrFun h64Addr k)))),
      hM.2.2.1.trans (hBR.2.2.1.trans (hAF.2.2.1.trans
        (hA.2.2.1.trans (by rw [hFetchRegs]; exact congrFun hIntAddr .__supported_pa_size)))),
      hM.2.2.2.1.trans (hBR.2.2.2.1.trans (hCfgB.trans (hAF.2.2.2.1.trans hA.2.2.2.1))),
      hM.2.2.2.2.trans (hBR.2.2.2.2.trans (hS1B.trans (hAF.2.2.2.2.trans hA.2.2.2.2)))⟩
  have hPcMidS : sMid.regs._PC = s.regs._PC := hPcMid.trans ((by rw [hFetchRegs]; rfl : sFetch.regs._PC = sAddr.regs._PC).trans hPcAddr)
  have hPsMidS : sMid.regs.PSTATE = s.regs.PSTATE := hPsMid.trans ((by rw [hFetchRegs]; rfl : sFetch.regs.PSTATE = sAddr.regs.PSTATE).trans hPsAddr)
  have hFiMidS : sMid.regs.FeatureImpl = s.regs.FeatureImpl := hFiMid.trans ((by rw [hFetchRegs]; rfl : sFetch.regs.FeatureImpl = sAddr.regs.FeatureImpl).trans hFiAddr)
  have hNoBtiMid : sMid.regs.PSTATE.BTYPE = 0#2 := by rw [hPsMidS]; exact hnoBti
  -- 4. __DecodeExecute .__A64 (LdrImmU.encode x) sMid → loadUProg → Mem_read va 8 acc sLoad
  have hLdrReady : UserReady LdrImmU.form sMid := {
    el0 := hReadyMid.el0
    aarch64 := hReadyMid.aarch64
    aa64el0 := hReadyMid.aa64el0
    seeLt := by
      have hsee : Register.SEE.get sMid.regs < 0 := hReadyMid.seeClean
      have hidx : (LdrImmU.form.seeIndex : Int) = 630 := rfl
      omega
    seeGe := fun _ hf => by cases hf
    noAArch32Above := hReadyMid.noAArch32Above
    implementationParameters := hReadyMid.implementationParameters
    securityEncoding := hReadyMid.securityEncoding
    census := hReadyMid.census
  }
  have hSeeLt : (Register.SEE.get sMid.regs <b LdrImmU.form.seeIndex) = true := by
    have hlt : Register.SEE.get sMid.regs < LdrImmU.form.seeIndex := hLdrReady.seeLt
    exact decide_eq_true hlt
  have hDecEq := LdrImmU.decode_eq real x (sMid.regs._PC.toNat : Int) sMid hSeeLt
  let sAfterDec : State := BtiStep.bumpsState [4471, 4472, 4473]
    { sMid with regs := Register.SEE.set LdrImmU.form.seeIndex sMid.regs }
  have hAfterDecRegs : sAfterDec.regs = Register.SEE.set LdrImmU.form.seeIndex sMid.regs := rfl
  have hEod : __ArmCertEndOfDecode () sAfterDec = .ok () sAfterDec :=
    c1_eod_ok_of_noBti sAfterDec
      (by rw [hAfterDecRegs]; exact hStepMid.user.aarch64)
      (by rw [hAfterDecRegs]; exact hStepMid.user.aa64el0)
      (by rw [hAfterDecRegs]; exact hNoBtiMid)
  have hMemReady : MemStep.MemReady sAfterDec := {
    el0 := by rw [hAfterDecRegs]; exact hReadyMid.el0
    nRW := by rw [hAfterDecRegs]; exact hReadyMid.aarch64
    aa64el0 := by rw [hAfterDecRegs]; exact hReadyMid.aa64el0
    noAArch32Above := by rw [hAfterDecRegs]; exact hReadyMid.noAArch32Above
    implementationParameters := by rw [hAfterDecRegs]; exact hReadyMid.implementationParameters
    securityEncoding := by rw [hAfterDecRegs]; exact hReadyMid.securityEncoding
  }
  have hExecEq := LdrImmU.exec_eq x sAfterDec hMemReady
  have hDsz : LdrImmU.dsz x = 64 := by simp [LdrImmU.dsz, hx64]
  have hRegsz : LdrImmU.regsz x = 64 := by simp [LdrImmU.regsz, hx64]
  have hRnNe31 : x.Rn.toNat ≠ 31 := fun h => hxRn (BitVec.eq_of_toNat_eq h)
  let sBump : State := bumpState 4464 (bumpState 4463 sAfterDec)
  let acc : AccessDescriptor := accGPR0 .MemOp_LOAD false false (x.Rn.toNat != 31) (adDraw sBump) sBump.regs
  let sLoad : State := skipState (accSites sBump.regs) (bumpState 769 sBump)
  have hLoadRegs : sLoad.regs = sAfterDec.regs := by
    simp only [sLoad, skipState_regs, bump_regs, sBump]
  have hSkipMem : ∀ (l : List Nat) (u : State), (skipState l u).mem = u.mem := by
    intro l; induction l with | nil => intro _; rfl | cons _ _ ih => intro u; exact ih _
  have hLoadMem : sLoad.mem = s.mem := by
    have hBumpsMem : ∀ (l : List Nat) (u : State), (BtiStep.bumpsState l u).mem = u.mem := by
      intro l; induction l with | nil => intro _; rfl | cons _ _ ih => intro u; exact ih _
    rw [show sLoad.mem = sAfterDec.mem from hSkipMem _ _,
        show sAfterDec.mem = sMid.mem from hBumpsMem _ _]
    exact hMidFrame.1
  have hVaLoad : rd64 x.Rn sLoad.regs + LdrImmU.offset x = va := by
    show rd64 x.Rn sLoad.regs + LdrImmU.offset x = rd64 x.Rn s.regs + LdrImmU.offset x
    unfold rd64; rw [hLoadRegs, hAfterDecRegs]
    change (if x.Rn.toNat = 31 then 0#64 else (sMid.regs.gpr[x.Rn.toNat]?).getD 0) + _ = _
    rw [hMidFrame.2.1]
  have hNsLoad : NonSecureCycle sLoad.regs := by
    have hfeq : sLoad.regs.FeatureImpl = s.regs.FeatureImpl := by rw [hLoadRegs, hAfterDecRegs]; exact hFiMidS
    have hseq : sLoad.regs.bank_BitVec_64 .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3 := by
      rw [hLoadRegs, hAfterDecRegs]; exact hMidFrame.2.2.1 .SCR_EL3 (by decide)
    exact UserView.nonSecure_of_config (by unfold cycleConfig; exact Prod.ext hfeq hseq) hns
  have hSec0Load : security0 sLoad.regs = .SS_NonSecure := by
    unfold security0
    simp only [hNsLoad.1, Bool.false_eq_true, ↓reduceIte, hNsLoad.2.1, Bool.not_true,
      hNsLoad.2.2, beq_self_eq_true]
  have hSec0Bump : security0 sBump.regs = .SS_NonSecure := by
    have hbr : sBump.regs = sLoad.regs := by rw [hLoadRegs]; rfl
    rw [hbr]; exact hSec0Load
  have hAccProps : acc.acctype = .AccessType_GPR ∧ acc.el = EL0 ∧ acc.ss = .SS_NonSecure ∧
      acc.read = true ∧ acc.write = false ∧ acc.atomicop = false ∧
      acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false := by
    have htme : tmeFlag sBump.regs = false := by
      have hfi : sBump.regs.FeatureImpl = s.regs.FeatureImpl := by
        have hbr : sBump.regs = sLoad.regs := by rw [hLoadRegs]; rfl
        rw [hbr, hLoadRegs, hAfterDecRegs]; exact hFiMidS
      unfold tmeFlag featureAt
      rw [hfi]
      have hno : featureAt s.regs .FEAT_TME = false := hsyncCfg.2.1
      unfold featureAt at hno
      simp [hno]
    unfold acc accGPR0 accGPR accEL
    simp [hSec0Bump, htme]
    exact ⟨rfl, rfl⟩
  obtain ⟨hAccGpr, hAccEl0, hAccNs, hAccRead, hAccWrite, hAccNoAtom, hAccPlain⟩ := hAccProps
  -- 5. Build InScope sLoad va acc c
  have hCfgLoad : Translate.cfgAt sLoad va = some c := by
    have hCfgS : Translate.cfgAt sAddr va = some c := by rw [hCfgAddr]; exact hDataCfg
    have hCfgF : Translate.cfgAt sFetch va = some c := by
      have hStep1' : Translate.cfgAt { sAddr with regs := sFetch.regs } va = Translate.cfgAt sAddr va := by
        rw [hFetchRegs]; unfold fetchRegs
        change Translate.cfgAt (W Register.InGuardedPage _ (W Register.__InstructionStep _ (W Register.BTypeCompatible _ sAddr))) va = _
        rw [FetchCongr.cfgAt_Igp, FetchCongr.cfgAt_Step, FetchCongr.cfgAt_Btype]
      rw [cfgAt_regs_only { sAddr with regs := sFetch.regs } sFetch va rfl, hStep1', hCfgS]
    have hCfgM : Translate.cfgAt sMid va = some c := hMidFrame.2.2.2.2.1.trans hCfgF
    have hCfgAD : Translate.cfgAt sAfterDec va = some c := by
      have h1 := SeeScope.cfgAt_See sMid LdrImmU.form.seeIndex va
      rw [cfgAt_regs_only (W Register.SEE LdrImmU.form.seeIndex sMid) sAfterDec va hAfterDecRegs, h1, hCfgM]
    rw [cfgAt_regs_only sAfterDec sLoad va hLoadRegs, hCfgAD]
  have hS1Load : Translate.runVal (AArch64_S1Enabled c.regime acc.acctype) sLoad = some true := by
    rw [hAccGpr]
    have hS1_1 : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) s1 = some true :=
      (hS1Same hSame1.1).trans hDataS1
    have hS1Pref : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sPref = some true := by
      rw [hPrefEq]
      exact (FetchCongr.runVal_write ((CyclePrefix.PipeKeep.iff _).1
        (CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR)) () s1).trans hS1_1
    have hS1Addr : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sAddr = some true := by
      rw [hAddrEq]
      change Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR)
        (W Register.ShouldAdvanceSS true (W Register.ShouldAdvanceIT false sPref)) = some true
      rw [FetchCongr.runVal_write ((CycleAddress.AdvanceSSKeep.iff _).1
            (_root_.AdvanceSSAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR)),
          FetchCongr.runVal_write ((CycleAddress.AdvanceITKeep.iff _).1
            (_root_.AdvanceITAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR))]
      exact hS1Pref
    have hS1Fetch : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sFetch = some true := by
      rw [hS1Same (u := W Register.InGuardedPage (fetchGuarded sAddr sAddr.regs._PC)
            (W Register.__InstructionStep false (W Register.BTypeCompatible false sAddr))) hFetchRegs,
          FetchCongr.runVal_write ((IgpCongr.IgpKeep.iff _).1
            (_root_.IgpKeepAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR)),
          FetchCongr.runVal_write ((FetchCongr.StepKeep.iff _).1
            (_root_.StepAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR)),
          FetchCongr.runVal_write ((FetchCongr.BtypeKeep.iff _).1
            (_root_.BtypeAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR))]
      exact hS1Addr
    have hS1Mid : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sMid = some true :=
      hMidFrame.2.2.2.2.2.trans hS1Fetch
    have hS1AD : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sAfterDec = some true := by
      rw [hS1Same (u := W Register.SEE LdrImmU.form.seeIndex sMid) hAfterDecRegs,
          FetchCongr.runVal_write ((SeeScope.SeeKeep.iff _).1
            (_root_.SeeAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR))]
      exact hS1Mid
    exact (hS1Same hLoadRegs).trans hS1AD
  have hCurLoad : Translate.runVal (CurrentSecurityState ()) sLoad = some acc.ss := by
    rw [hAccNs]
    have hcur := securityStateAtEL0_run sLoad
      (by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.noAArch32Above)
      (by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.securityEncoding)
    have hEl0L : sLoad.regs.PSTATE.EL = EL0 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.el0
    unfold Translate.runVal CurrentSecurityState
    simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, hEl0L, hcur, hSec0Load]
  have hUserL : Debug.UserCtx sLoad := {
    el0 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.el0
    aarch64 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.aarch64
    aa64el0 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.aa64el0
    noAArch32Above := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.noAArch32Above
    securityEncoding := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.securityEncoding
    pmuCounters := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.census.pmuCounters
  }
  have hOffL : Debug.Off sLoad := by
    have base : Debug.Off sAfterDec := SeeScope.off_decodePrefix LdrImmU.form.seeIndex _ hStepMid.off
    have hSkipTags : ∀ (l : List Nat) (u : State), (skipState l u).tags = u.tags := by
      intro l; induction l with | nil => intro _; rfl | cons _ _ ih => intro u; exact ih _
    have hSkipEv : ∀ (l : List Nat) (u : State), (skipState l u).events = u.events := by
      intro l; induction l with | nil => intro _; rfl | cons _ _ ih => intro u; exact ih _
    have same : Same sAfterDec sLoad := ⟨hLoadRegs, hSkipMem _ _, hSkipTags _ _, hSkipEv _ _⟩
    obtain ⟨word, edscr, hde, tda, status⟩ := base.noHalt.edscr
    have r := same.1
    exact ⟨by rw [r]; exact base.mdscr,
      ⟨⟨word, SeeScope.answers_same edscr same, hde, tda, status⟩,
        SeeScope.answers_same base.noHalt.edeccr same, by rw [r]; exact base.noHalt.edecr⟩,
      SeeScope.answers_same base.speOff same, by rw [r]; exact base.speIdle,
      by rw [r]; exact SeeScope.answers_same base.brbeOff same⟩
  have hDbgLoad : (∃ g, Translate.runVal (AArch64_GenerateDebugExceptions ()) sLoad = some g ∧
      (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get sLoad.regs) = 0#1)) ∧
      Translate.runVal (HaltOnBreakpointOrWatchpoint ()) sLoad = some false :=
    UserView.el0_scope_debug hUserL hOffL hNsLoad.1 hSec0Load
  have hAccessLoad : accessOf acc true = { write := false, read := true, fetch := false, aligned := true } := by
    unfold accessOf; simp [hAccGpr, hAccRead, hAccWrite]; rfl
  have hInScopeLoad : InScope sLoad va acc c := {
    cfg := hCfgLoad
    el0 := hAccEl0
    nonsecure := hAccNs
    kind := Or.inl hAccGpr
    plain := hAccPlain
    s1on := hS1Load
    execEL0 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.el0
    aarch64 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.aarch64
    aa64el0 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.aa64el0
    noA32 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.noAArch32Above
    curSS := hCurLoad
    noSPE := by rw [hLoadRegs, hAfterDecRegs]; exact hStepMid.off.speIdle
    debugQuiet := hDbgLoad
    descMem := by
      intro a ha i hi
      have hReadsSub : ∀ p ∈ (translate c (memOf sLoad) (accessOf acc true) va).reads,
          p ∈ (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1 := by
        intro p hp
        have hm : memOf sLoad = memOf s := by unfold memOf; rw [hLoadMem]
        rw [hm] at hp
        rcases translate_cases c (memOf s) (accessOf acc true) va with hpre | ⟨hpreF, _, _, _, hw⟩ | ⟨_, _, _, _, _, _, hw⟩
        · rw [translate_noleaf c (memOf s) (accessOf acc true) va hpre] at hp; cases hp
        · rw [translate_walkErr c (memOf s) (accessOf acc true) va hpreF hw] at hp; rw [hw]; exact hp
        · rcases hWalkFault with hpreT | ⟨_, _, hErr⟩
          · rw [translate_noleaf c (memOf s) (accessOf acc true) va (by rw [hAccessLoad]; exact hpreT)] at hp; cases hp
          · rw [hw] at hErr; cases hErr
      obtain ⟨hmmio, hpa56, hsome⟩ := hDataWalkMem a (hReadsSub a ha)
      have hm0 := hmmio i hi
      unfold isMMIO at hm0
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm0
      exact ⟨by rw [hLoadMem]; exact hsome i hi, hm0.1, hm0.2⟩
  }
  -- 6. Terminal predicate + AArch64_Abort proof
  let terminal (t : State) : Prop :=
    ∃ (evState : State) (el : BitVec 2) (rec : ExceptionRecord),
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_DataAbort ∧
      ExceptionClass.ofException rec.exceptype = .dataAbort ∧
      rec.syndrome.getLsbD 6 = false ∧
      t.regs.PSTATE.EL = el ∧
      t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) = va ∧
      IsaWitness.Std.Exception.Iesb.Receipt IsaWitness.Std.Exception.Iesb.entrySub el rec s.regs._PC 0 evState t ∧
      ExceptionReceiptOutcome .dataAbort evState t ∧
      evState.regs = sLoad.regs ∧
      evState.mem = sLoad.mem ∧
      evState.tags = sLoad.tags ∧
      (el = 2#2 → (el2Enabled evState).1 = true) ∧
      AArch64_TakeException el rec s.regs._PC 0 evState = .error (.User (.Error_ExceptionTaken ())) t ∧
      IsaWitness.Std.Exception.Iesb.EntryCtx el evState ∧
      IsaWitness.Std.Exception.CatchQuiet evState
  have hAbortEntry : ∀ (fault : FaultRecord) (before : State),
      TranslationFaultShape fault → fault.access = acc → fault.write = false →
      before.regs = sLoad.regs → before.mem = sLoad.mem → before.tags = sLoad.tags →
      ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
    intro fault before shape hAccEq hFWrite hRegsEq hMemEq hTagsEq
    have hUserB : Debug.UserCtx before := userCtx_congr hUserL hRegsEq
    have hNoNv2B : featureAt before.regs .FEAT_NV2 = false := by
      rw [hRegsEq, hLoadRegs, hAfterDecRegs]; simp [featureAt, hFiMidS]; exact hNoNv2
    have hNoPfarB : featureAt before.regs .FEAT_PFAR = false := by
      rw [hRegsEq, hLoadRegs, hAfterDecRegs]; simp [featureAt, hFiMidS]; exact hsyncCfg.1.2.2.2.2.2.1
    have hLead := dataAbort_handoff_wnr va fault before hUserB shape
      (by rw [hAccEq]; exact hAccGpr) (by rw [hAccEq]; exact hAccNoAtom) hFWrite hNoNv2B hNoPfarB
    obtain ⟨action, evPre, hAction, hSameEvPre, hAbortRun⟩ := hLead
    obtain ⟨rec, hRecKind, hRecPa, hRecVa, hRecWnr, rfl⟩ := hAction
    let el := abortTarget (el2Enabled before).1 ((Register.HCR_EL2.get before.regs).getLsbD 27) false
    have hEl12 : el = 1#2 ∨ el = 2#2 := by
      unfold el abortTarget
      cases (el2Enabled before).1 <;> cases (Register.HCR_EL2.get before.regs).getLsbD 27 <;> simp
    obtain ⟨evState, hTakeEv, hEvRegsPre, hEvMemPre, hEvTagsPre⟩ :
        ∃ out, take_exception (some fault) evPre = .ok () out ∧
          out.regs = evPre.regs ∧ out.mem = evPre.mem ∧ out.tags = evPre.tags := ⟨_, rfl, rfl, rfl, rfl⟩
    have hEvRegsBefore : evState.regs = before.regs := hEvRegsPre.trans hSameEvPre.1
    have hEvRegsS : evState.regs.FeatureImpl = s.regs.FeatureImpl := by
      rw [hEvRegsBefore, hRegsEq, hLoadRegs, hAfterDecRegs]; exact hFiMidS
    have hHaltedE : haltedAt evState.regs = false := by
      rw [hEvRegsBefore, hRegsEq]; exact haltedAt_of_off hOffL
    have hUserE : Debug.UserCtx evState := userCtx_congr hUserB hEvRegsBefore
    have hTargetE : el ≠ 0#2 ∧ el ≠ 3#2 ∧ (el = 2#2 → (el2Enabled evState).1 = true) := by
      have h1 : el ≠ 0#2 ∧ el ≠ 3#2 := by rcases hEl12 with h | h <;> rw [h] <;> decide
      refine ⟨h1.1, h1.2, fun h2 => ?_⟩
      unfold el abortTarget at h2
      have hEq2 : (el2Enabled evState).1 = (el2Enabled before).1 :=
        el2Enabled_congr before evState hEvRegsBefore hUserB.noAArch32Above.2.2
      rw [hEq2]
      cases he2 : (el2Enabled before).1
      · rw [he2] at h2; simp at h2
      · rfl
    have hCtxE : IsaWitness.Std.Exception.Iesb.EntryCtx el evState :=
      exceptionEntry_ctx_of_halted evState evState (same_refl' evState) hUserE hHaltedE
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.2.2.2.1)
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.2.1)
        el hEl12 hTargetE.2.2
    have hQuietE : IsaWitness.Std.Exception.CatchQuiet evState := by
      unfold IsaWitness.Std.Exception.CatchQuiet
      rw [hEvRegsBefore, hRegsEq, hLoadRegs, hAfterDecRegs]
      exact hReadyMid.cfg.catchQuiet
    have hCfgE : IsaWitness.Std.Exception.EntryLivenessConfig evState.regs :=
      IsaWitness.Std.Exception.EntryLivenessConfig.intro
        hUserE.aa64el0
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.1)
        hUserE.noAArch32Above
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.2.2.1)
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.2.2.2.1)
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.2.2.2.2.1)
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.2.2.2.2.2.1)
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.2.2.2.2.2.2.1)
        (by rw [hEvRegsBefore, hRegsEq, hLoadRegs, hAfterDecRegs]; exact hReadyMid.implementationParameters)
    have hKindL : IsaWitness.Std.Exception.EntryLivenessKind rec.exceptype := by
      rw [hRecKind]; exact (entryLivenessKind_iff _).2 (by simp)
    have hLenL : IsaWitness.Std.Exception.EntryReportReadsLength rec.exceptype → evState.regs.__ThisInstrEnc ≠ .__T16 := by
      intro _
      have h1 : evState.regs.__ThisInstrEnc = .__A64 := by
        rw [hEvRegsBefore, hRegsEq, hLoadRegs, hAfterDecRegs]; exact hEncMid
      rw [h1]; intro h; cases h
    have hPcBefore : before.regs._PC = s.regs._PC := by
      rw [hRegsEq, hLoadRegs, hAfterDecRegs]; exact hPcMidS
    obtain ⟨t, hTaken⟩ := takeException_el0_taken el rec before.regs._PC 0 evState hCtxE hQuietE
      hUserE.el0 hCfgE ⟨hKindL, hLenL, hRecPa⟩
    have hObs := (Iesb.takeException_observed el rec before.regs._PC 0 evState hCtxE hQuietE).2
      (.Error_ExceptionTaken ()) t hTaken
    have hFar := takeException_far_dataAbort el hEl12 rec hRecKind before.regs._PC 0 evState hCtxE hQuietE t hTaken
    have hElT : t.regs.PSTATE.EL = el := by
      obtain ⟨q, _, -, -, -, hps, -⟩ := hObs.2
      rw [hps]; unfold IsaWitness.Std.Exception.entryPState
      cases q.mte <;> cases q.ssbs <;> cases q.bti <;> cases q.uao <;> cases q.panSet <;> cases q.nmi <;> rfl
    have hClass : ExceptionClass.ofException rec.exceptype = .dataAbort := by rw [hRecKind]; rfl
    have hReceiptS : Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 evState t := by
      rw [← hPcBefore]; exact hObs.2
    have hOutcome : ExceptionReceiptOutcome .dataAbort evState t :=
      ⟨el, rec, before.regs._PC, 0, hEl12, hClass.symm, hElT, hObs.2⟩
    have hEvMemBefore : evState.mem = before.mem := hEvMemPre.trans hSameEvPre.2.1
    have hEvTagsBefore : evState.tags = before.tags := hEvTagsPre.trans hSameEvPre.2.2.1
    have hTakenS : AArch64_TakeException el rec s.regs._PC 0 evState = .error (.User (.Error_ExceptionTaken ())) t := by
      rw [← hPcBefore]; exact hTaken
    refine ⟨t, ?_, evState, el, rec, hEl12, hRecKind, hClass, hRecWnr, hElT, hFar.trans hRecVa, hReceiptS, hOutcome,
      hEvRegsBefore.trans hRegsEq, hEvMemBefore.trans hMemEq, hEvTagsBefore.trans hTagsEq, hTargetE.2.2,
      hTakenS, hCtxE, hQuietE⟩
    rw [hAbortRun]
    simp only [bind, EStateM.bind, hTakeEv]; exact hTaken
  -- 7. Translate + Mem_read va 8 acc sLoad = .error (.User (.Error_ExceptionTaken ())) t ∧ terminal t
  have hAllFaults : ∀ alt ∈ (translate c (memOf sLoad) (accessOf acc true) va).alts,
      ∃ kind level, alt.outcome = .fault kind level := by
    intro alt halt
    have hm : memOf sLoad = memOf s := by unfold memOf; rw [hLoadMem]
    rw [hm, hAccessLoad] at halt
    rcases hWalkFault with hpreT | ⟨k, l, hErr⟩
    · rw [translate_noleaf c (memOf s) _ va hpreT, List.mem_singleton] at halt
      subst alt; exact ⟨.translation, 0, rfl⟩
    · by_cases hpre : (c.epd || c.vaOutOfRange { write := false, read := true, fetch := false, aligned := true } va || c.e0pd) = true
      · rw [translate_noleaf c (memOf s) _ va hpre, List.mem_singleton] at halt
        subst alt; exact ⟨.translation, 0, rfl⟩
      · rw [translate_walkErr c (memOf s) _ va hpre (Prod.ext rfl hErr), List.mem_singleton] at halt
        subst alt; exact ⟨k, l, rfl⟩
  have hTranslateFault : ∀ st, Frame sLoad st → ∃ ad u,
      AArch64_TranslateAddress va acc (IsAligned__1 va 8) 8 st = .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
    intro cut frame
    rw [hAligned]
    have scopeCut := inScope_same_regs_mem hInScopeLoad frame.1 frame.2.1
    obtain ⟨ad, beforeAbort, translated, alt, member, _, agrees, walked, _, abi⟩ :=
      IsaWitness.Std.Exception.translateAddress_with_fault_shape scopeCut true 8
    have bytes : memOf cut = memOf sLoad := by unfold memOf; rw [frame.2.1]
    obtain ⟨kind, level, outcome⟩ := hAllFaults alt (by simpa only [bytes] using member)
    rw [outcome] at agrees
    simp only [Agrees] at agrees
    have hFault : IsFault ad = true := by rw [IsFault, agrees.2.1]; cases kind <;> rfl
    obtain ⟨shape, hAccess⟩ := abi hFault
    have hWriteFalse : ad.fault.write = false :=
      translateAddress_walkFault_write hInScopeLoad frame hAccGpr hAccRead hAccWrite
        (by
          rw [hAccessLoad]
          have hm : memOf sLoad = memOf s := by unfold memOf; rw [hLoadMem]
          rw [hm]; exact hWalkFault)
        translated
    have hLeafRegs : (leafBase acc (translate c (memOf cut) (accessOf acc true) va) cut).regs = cut.regs := by
      unfold leafBase; split
      · rw [regsAt_data (by rw [hAccGpr]; rfl)]
      · rfl
    have hLeafMem : (leafBase acc (translate c (memOf cut) (accessOf acc true) va) cut).mem = cut.mem := by
      unfold leafBase; split
      · rfl
      · rfl
    have hLeafTags : (leafBase acc (translate c (memOf cut) (accessOf acc true) va) cut).tags = cut.tags := by
      unfold leafBase; split <;> rfl
    have hAbortRegs := walked.1.trans (hLeafRegs.trans frame.1)
    have hAltUpdNone : alt.update = none := by
      have hUpd : ∀ a ∈ (translate witLdrDataCfg (fun addr => (lookupEntries witLdrEntries addr).getD 0#8)
          { write := false, read := true, fetch := false, aligned := true } 0x40000000#64).alts, a.update = none := by
        decide +kernel
      have hmemEq : memOf cut = fun addr => (lookupEntries witLdrEntries addr).getD 0#8 := by
        rw [bytes]; unfold memOf; rw [hLoadMem]; exact memOf_witLdr
      have haccEq : accessOf acc true = { write := false, read := true, fetch := false, aligned := true } := by
        rw [hAccessLoad]
      have hvaEq : va = 0x40000000#64 := hvaConcrete
      exact hUpd alt (by simpa only [hmemEq, haccEq, hvaEq] using member)
    have hAbortMem : beforeAbort.mem = sLoad.mem := by
      have hw := walked.2.1
      rw [hAltUpdNone] at hw
      exact hw.trans (hLeafMem.trans frame.2.1)
    have hAbortTags := walked.2.2.2.2.2.2.trans (hLeafTags.trans frame.2.2.2.2.2.2)
    obtain ⟨final, taken, term⟩ := hAbortEntry ad.fault beforeAbort shape hAccess hWriteFalse hAbortRegs hAbortMem hAbortTags
    exact ⟨ad, beforeAbort, translated, hFault, final, taken, term⟩
  have hIsAl8 : isAligned va 8 = true := by
    cases h : isAligned va 8
    · exfalso; have hfa : IsAligned__1 va 8 = false := isAligned1_false va 8 (by decide) h; rw [hAligned] at hfa; cases hfa
    · rfl
  have hInQ16 : inQuantity16 va 8 :=
    inQuantity16_of_aligned (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hIsAl8
  have hMemReadFault : ∃ final, Mem_read va 8 acc sLoad = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
    have hLseL : featureAt sLoad.regs .FEAT_LSE2 = true := by
      rw [hLoadRegs, hAfterDecRegs]; simp [featureAt, hFiMidS]; exact hLse2
    have hMteL : featureAt sLoad.regs .FEAT_MTE2 = false := by
      rw [hLoadRegs, hAfterDecRegs]; simp [featureAt, hFiMidS]; exact hNoMte2
    have hNoHalves : (acc.acctype == .AccessType_ASIMD && (8 : Nat) == 16 && IsAligned__1 va 8) = false := by
      rw [hAccGpr]; rfl
    have hMem2 : ∃ final, Mem_read__2 va 8 acc false false sLoad = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
      let taken (result : EStateM.Result (Sail.Error ArmFull.exception) State (BitVec (8 * 8))) :=
        ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final
      change taken (Mem_read__2 va 8 acc false false sLoad)
      unfold Mem_read__2
      dsimp only
      simp only [Bool.false_eq_true, ite_false, hNoHalves]
      refine result_after_ok (P := taken)
        (Runs.frameOk (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
          (fun _ _ frame => frame)) fun _ t1 f1 => ?_
      refine result_after_ok (P := taken)
        (Runs.frameOk (FrameOk.bind (FrameOk.occ 1641)
          (fun label => FrameOk.map (Sail.BitVec.castWidth (m := 8 * 8))
            (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((8 : Int) * 8)))))
          (fun _ _ frame => frame)) fun _ t2 f2 => ?_
      have total := f1.trans f2
      have hAlInt : IsAligned__1 va (↑(8 : Nat)) = true := hAligned
      simp only [hAlInt, Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
      have lseOn : HaveLSE2Ext () t2 = .ok true t2 := by rw [HaveLSE2Ext, feature_run, total.1, hLseL]
      have inQ : AllInAlignedQuantity va 8 16 t2 = .ok true t2 := by
        unfold AllInAlignedQuantity
        rw [bind_okS (show ArmFull.assert ((8 : Int) ≤b 16) _ t2 = .ok () t2 from rfl)]
        exact congrArg (fun r => EStateM.Result.ok r t2) hInQ16
      have query : (do if ← HaveLSE2Ext () then AllInAlignedQuantity va 8 16 else pure false : SailM Bool) t2 = .ok true t2 := by
        rw [bind_okS lseOn]; simpa only [ite_true] using inQ
      rw [bind_assoc]
      refine result_after_ok (P := taken)
        (⟨true, t2, query, rfl, rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va 8 16 else pure false) t2
          (fun enabled st => enabled = true ∧ st = t2)) fun _ st post => ?_
      obtain ⟨rfl, rfl⟩ := post
      simp only [ite_true]
      obtain ⟨final, abort, term⟩ := memSingleRead_fault_taken_with_terminal terminal st va 8 acc true false
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hInQ16
        (by rw [total.1]; exact hLseL) (by rw [total.1]; exact hMteL)
        (fun cut last => by
          have := hTranslateFault cut (total.trans last)
          rwa [hAligned] at this)
      exact ⟨final, by simp only [Functor.map, EStateM.map, bind, EStateM.bind, abort], term⟩
    obtain ⟨final, abort, term⟩ := hMem2
    refine ⟨final, ?_, term⟩
    unfold Mem_read
    rw [bind_okS (show ArmFull.assert (((((8 == 1) || (8 == 2)) || (8 == 4)) || (8 == 8)) || (8 == 16))
      "sail-inputs/03-v8_base.sail:28178.48-28178.49" sLoad = .ok () sLoad from rfl)]
    simp only [Functor.map, EStateM.map, abort]
  obtain ⟨tEntry, hMemReadErr, evState, el, rec, hEl12, hRecKind, hClass, hWnr, hElEntry, hFarEntry, hRecEntry, hOutEntry, hEvRegsL, hEvMemL, hEvTagsL, hEl2Ev, hTakenS, hCtxEv, hQuietEv⟩ := hMemReadFault
  -- 8. Chain Mem_read error → loadUProg → LdrImmU.execBody → __DecodeExecute → execHandler → userEnd → __TopLevel ()
  have hDecA64 : (__DecodeA64 (real := real) sMid.regs._PC.toNat (LdrImmU.encode x) : SailM Unit) sMid =
      .error (.User (.Error_ExceptionTaken ())) tEntry := by
    rw [hDecEq]
    change EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => LdrImmU.execBody x) sAfterDec = _
    simp only [EStateM.bind, hEod, hExecEq, LdrImmU.execSpec, hDsz, hRegsz]
    unfold loadUProg
    simp only [Prog.run_bump, accGPRProg_run, baseProg, hRnNe31, ite_false, Prog.run_peek,
      Prog.run_call, Call.run, Mem.Call.run, dbytes]
    have hMem8 : Mem_read (rd64 x.Rn sLoad.regs + LdrImmU.offset x)
        (Int.toNatChecked (((64 : Nat) : Int).ediv 8)) acc sLoad =
        .error (.User (.Error_ExceptionTaken ())) tEntry := by
      rw [hVaLoad]; exact hMemReadErr
    dsimp only [sLoad, acc, sBump] at hMem8
    rw [hMem8]
  have hnotHalted : Halted () sMid = .ok false sMid := by
    rw [halted_run]; exact congrArg (EStateM.Result.ok · sMid) (haltedAt_of_off hStepMid.off)
  have hDecExecErr : (__DecodeExecute (real := real) .__A64 (LdrImmU.encode x) : SailM Unit) sMid =
      .error (.User (.Error_ExceptionTaken ())) tEntry := by
    -- launch-1: route through `decodeExecute_eq_of_noSee` (ExceptionTaken is not SEE) instead of unfolding
    -- `ExecuteA64`, which did not finish elaborating.
    have hNoSee : UserView.Decode.NoSee
        ((__DecodeA64 (real := real) (BitVec.toNat sMid.regs._PC) (LdrImmU.encode x) : SailM Unit) sMid) := by
      rw [hDecA64]; exact (rfl : IsSEE (exception.Error_ExceptionTaken ()) = false)
    rw [UserView.Decode.decodeExecute_eq_of_noSee (LdrImmU.encode x) sMid hStepMid.off hNoSee]
    exact hDecA64
  -- 9. Show CycleEpilogueReady tEntry and run userEnd tEntry = .ok () t
  have hEpReady : UserView.CycleEpilogueReady tEntry := by
    obtain ⟨_, _, _, _, _, _, _, _, hFpRest, _, _⟩ := hRecEntry
    have hFiEq : tEntry.regs.FeatureImpl = sLoad.regs.FeatureImpl := by
      have hnot : Loc.field .FeatureImpl ∉ IsaWitness.Std.Exception.entryFootprint el
          (IsaWitness.Std.Exception.Iesb.entrySub.sve ++ IsaWitness.Std.Exception.Iesb.entrySub.brbe ++ IsaWitness.Std.Exception.Iesb.entrySub.spe) := by
        rcases hEl12 with rfl | rfl <;> decide
      have h1 := congrArg Regs.FeatureImpl hFpRest
      rw [c1_restore_feat_not_mem _ hnot] at h1
      exact h1.trans (congrArg Regs.FeatureImpl hEvRegsL)
    have hSpeEq : Register.SPESampleInFlight.get tEntry.regs = false := by
      have hnot : Loc.bBool .SPESampleInFlight ∉ IsaWitness.Std.Exception.entryFootprint el
          (IsaWitness.Std.Exception.Iesb.entrySub.sve ++ IsaWitness.Std.Exception.Iesb.entrySub.brbe ++ IsaWitness.Std.Exception.Iesb.entrySub.spe) := by
        rcases hEl12 with rfl | rfl <;> decide
      have h1 := congrArg (fun r : Regs => r.bank_Bool .SPESampleInFlight) hFpRest
      rw [c1_restore_bool_not_mem _ .SPESampleInFlight hnot] at h1
      change tEntry.regs.bank_Bool .SPESampleInFlight = false
      rw [h1, hEvRegsL]
      exact hOffL.speIdle
    have h64Keep : ∀ k ∈ ([.SCR_EL3, .MDSCR_EL1] : List Bank_BitVec_64),
        tEntry.regs.bank_BitVec_64 k = sLoad.regs.bank_BitVec_64 k := by
      intro k hk
      have hnot : Loc.bBitVec_64 k ∉ IsaWitness.Std.Exception.entryFootprint el
          (IsaWitness.Std.Exception.Iesb.entrySub.sve ++ IsaWitness.Std.Exception.Iesb.entrySub.brbe ++ IsaWitness.Std.Exception.Iesb.entrySub.spe) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hEl12 with rfl | rfl <;> rcases hk with rfl | rfl <;> decide
      have h1 := congrArg (fun r : Regs => r.bank_BitVec_64 k) hFpRest
      rw [c1_restore_bank64_not_mem _ k hnot] at h1
      exact h1.trans (congrArg (fun r : Regs => r.bank_BitVec_64 k) hEvRegsL)
    have hScrEq : tEntry.regs.bank_BitVec_64 .SCR_EL3 = sLoad.regs.bank_BitVec_64 .SCR_EL3 := h64Keep .SCR_EL3 (by decide)
    have hMdscrEq : tEntry.regs.bank_BitVec_64 .MDSCR_EL1 = sLoad.regs.bank_BitVec_64 .MDSCR_EL1 := h64Keep .MDSCR_EL1 (by decide)
    refine ⟨hSpeEq, fun _ => ?_⟩
    refine ⟨by unfold featureAt; rw [hFiEq]; exact hNsLoad.1,
      by have h := hNsLoad.2.1; unfold haveEL featureAt at h ⊢; rw [hFiEq]; exact h,
      by change _get_SCR_EL3_Type_NS (tEntry.regs.bank_BitVec_64 .SCR_EL3) = 1#1; rw [hScrEq]; exact hNsLoad.2.2,
      by have h := hUserL.noAArch32Above; unfold noAArch32Above featureAt at h ⊢; rw [hFiEq]; exact h,
      by unfold featureAt; rw [hFiEq]; exact hUserL.aa64el0,
      fun hEl2 => by
        have hel2 : el = 2#2 := by rw [← hElEntry]; exact hEl2
        have hOn := hEl2Ev hel2
        have hHas2 : haveEL evState.regs EL2 = true := by
          unfold el2Enabled at hOn
          cases h2 : haveEL evState.regs EL2
          · rw [h2] at hOn; cases hOn
          · rfl
        have hHas2T : haveEL tEntry.regs EL2 = true := by
          unfold haveEL featureAt at hHas2 ⊢
          rw [hFiEq, ← hEvRegsL]; exact hHas2
        have hAA64EL2 : featureAt tEntry.regs .FEAT_AA64EL2 = true := by
          have hNo32 : featureAt tEntry.regs .FEAT_AA32EL2 = false := by
            unfold featureAt; rw [hFiEq]; exact hUserL.noAArch32Above.2.1
          unfold haveEL at hHas2T
          simp [EL2, EL0, EL1, hNo32] at hHas2T
          exact hHas2T
        have hNsT : _get_SCRType_NS (Mk_SCRType (Register.SCR_EL3.get tEntry.regs)) = 1#1 := by
          change _get_SCR_EL3_Type_NS (tEntry.regs.bank_BitVec_64 .SCR_EL3) = 1#1
          rw [hScrEq]; exact hNsLoad.2.2
        unfold IsaWitness.Std.SimdAccess.el2At IsaWitness.Std.SimdAccess.hasEL2 IsaWitness.Std.SimdAccess.nonSecure
        simp [hAA64EL2]; exact Or.inl (Or.inr hNsT),
      by change _get_MDSCR_EL1_Type_SS (tEntry.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1
         rw [hMdscrEq]; exact hOffL.mdscr.1⟩

  -- 10. Pin el = 1#2
  have hFiEv : evState.regs.FeatureImpl = s.regs.FeatureImpl := by
    rw [hEvRegsL, hLoadRegs, hAfterDecRegs]; exact hFiMidS
  have hEl1 : el = 1#2 := by
    rcases hEl12 with rfl | rfl
    · rfl
    · have h2 := hEl2Ev rfl
      have hno2 : featureAt evState.regs .FEAT_AA64EL2 = false := by
        unfold featureAt; rw [hFiEv]
        exact witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hno2a : featureAt evState.regs .FEAT_AA32EL2 = false := by
        unfold featureAt; rw [hFiEv]
        exact witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hrun := el2Enabled_run evState
      have hhave : HaveEL EL2 evState = .ok false evState := by
        rw [Regime.haveEL_run]; unfold Regime.haveEL
        simp [EL2, EL0, EL1, hno2, hno2a]
      unfold EL2Enabled at hrun
      simp only [Bind.bind, EStateM.bind, hhave, Bool.false_eq_true, ite_false, pure, EStateM.pure] at hrun
      injection hrun with hfalse _
      rw [← hfalse] at h2; cases h2
  subst hEl1
  -- 11. _EDSCR preservation and __BranchTaken = true across AArch64_TakeException
  have hNoBrbeEv : featureAt evState.regs .FEAT_BRBE = false := by
    unfold featureAt; rw [hFiEv]
    exact witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hNoSpeEv : featureAt evState.regs .FEAT_SPE = false := by
    unfold featureAt; rw [hFiEv]
    exact witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hEdEntry, hBtEntry⟩ :=
    takeException_dataAbort_edscr_noBrbeSpe rec hRecKind s.regs._PC 0 evState tEntry
      hCtxEv hQuietEv hNoBrbeEv hNoSpeEv hTakenS
  -- 12. userEnd -> SyncEnd tEntry t + _EDSCR preserved
  obtain ⟨t, hSyncEnd, hEdFinal⟩ := c1_userEnd_syncEnd hEpReady hBtEntry
  have hUserEnd : UserView.userEnd tEntry = .ok () t := ((syncEnd_iff tEntry t).1 hSyncEnd).1
  -- 13. __TopLevel () s = .ok () t
  have hBtt1 : s1.regs.Branchtypetaken ≠ BranchType.BranchType_RESET := by rw [hSame1.1]; exact hbtt
  have hBttBeq : (BEq.beq s1.regs.Branchtypetaken BranchType.BranchType_RESET) = false := by
    cases hb : s1.regs.Branchtypetaken <;> first | rfl | exact absurd hb hBtt1
  have hTop : (__TopLevel (real := real) () : SailM Unit) s = .ok () t := by
    clear_value x s c
    have hEq := UserView.topLevel_userBody (real := real) UserView.cycleSplit UserView.userStep s hStepInit.off
    rw [hEq]
    have hBody : UserView.userBody (real := real) s1 = .ok () t := by
      unfold UserView.userBody
      simp only [bind, EStateM.bind, hPref, PreSail.sailTryCatch, sailTryCatch,
        EStateM.tryCatch, hAddr, hFetch, hMid, hDecExecErr, execHandler,
        IsSEE, IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure,
        EStateM.Backtrackable.restore, EStateM.dummyRestore, hUserEnd]
    simp only [bind, EStateM.bind, hDraws, PreSail.sailTryCatch, sailTryCatch,
      EStateM.tryCatch, hPend, Bool.not_false, ↓reduceIte,
      PreSail.readReg_apply, Register.Branchtypetaken, hBttBeq, Bool.false_eq_true, hBody]
  -- 14. ReachExec s sFetch sMid drawn witLdrWord
  have hReset : resetCheck s1 = .ok () s1 := by
    rw [resetCheck_eq]
    simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.Branchtypetaken, hBttBeq,
      Bool.false_eq_true, ite_false, pure, EStateM.pure]
  have hReachFetch : ReachFetch s sAddr drawn := by
    rw [reachFetch_iff]
    exact ⟨req, s0, s1, s1, sPref, hDraws, hPend, hReset, hPref, by rw [← hPcAddr]; exact hAddr⟩
  have hFetchPcS : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) sAddr = .ok (.__A64, witLdrWord) sFetch := by
    rwa [hPcAddr] at hFetch
  have hReachExec : ReachExec s sFetch sMid drawn witLdrWord := by
    rw [reachExec_iff]
    exact ⟨sAddr, hReachFetch, hFetchPcS, hMid⟩
  -- 15. classify invLdr witLdrWord = some d, cCase ∈ d.witness.spec.cases, cCase.prog = __DecodeA64
  have hmForm : witLdrWord &&& Form.«ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned».mask =
      Form.«ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned».value ∧
      ∀ rc ∈ Form.«ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned».reserved,
        witLdrWord &&& rc.1 ≠ rc.2 :=
    ⟨LdrImmU.encode_mask witLdrFields, fun rc hrc => by change rc ∈ ([] : List _) at hrc; cases hrc⟩
  let d : DecodedForm invLdr :=
    ⟨.«ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned»,
     LdrImmU.witness, rfl, Classical.choose (LdrImmU.witness.spec.encode_onto witLdrWord hmForm.1 hmForm.2)⟩
  have hClassEq : classify invLdr witLdrWord = some d := by
    unfold classify
    simp only [witLdrWord_classifyForm, invLdr, dif_pos hmForm, d]
  have hdFields : d.fields = x := by
    apply LdrImmU.encode_inj
    exact Classical.choose_spec (LdrImmU.witness.spec.encode_onto witLdrWord hmForm.1 hmForm.2)
  let cCase : Case d.witness.spec.Fields :=
    BtiStep.caseOff LdrImmU.execSpec LdrImmU.form.seeIndex [4471, 4472, 4473]
  have hcMem : cCase ∈ d.witness.spec.cases := by
    exact List.mem_cons_self
  have hcCtx : cCase.ctx.Holds sMid.regs := by
    intro a ha
    simp only [cCase, BtiStep.caseOff, List.mem_singleton] at ha
    subst ha
    have hnoBtiF : featureAt sMid.regs .FEAT_BTI = false := by
      unfold featureAt; rw [hFiMidS]
      exact witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Atom.holds, hnoBtiF]
  have hProgRun : (cCase.prog real d.fields).run sMid = .error (.User (.Error_ExceptionTaken ())) tEntry := by
    have hUrMid : UserReady LdrImmU.form sMid := {
      el0 := hReadyMid.el0
      aarch64 := hReadyMid.aarch64
      aa64el0 := hReadyMid.aa64el0
      noAArch32Above := hReadyMid.noAArch32Above
      implementationParameters := hReadyMid.implementationParameters
      securityEncoding := hReadyMid.securityEncoding
      census := hReadyMid.census
      seeLt := by
        have h1 : Register.SEE.get sMid.regs < 0 := hReadyMid.seeClean
        have h2 : (0 : Int) ≤ LdrImmU.form.seeIndex := by decide
        omega
      seeGe := fun lo hlo => by cases hlo
    }
    have hStep := LdrImmU.witness.step (real := real) cCase hcMem d.fields sMid.regs._PC.toNat sMid hUrMid hcCtx
    rw [hdFields] at hStep ⊢
    exact hStep.symm.trans hDecA64
  -- 16. ExceptionOutcomeFrom (d.witness.effects.writes ++ [.bInt .SEE]) .dataAbort sMid tEntry
  have hEvSeeMid : evState.regs = Register.SEE.set LdrImmU.form.seeIndex sMid.regs :=
    hEvRegsL.trans (hLoadRegs.trans hAfterDecRegs)
  have hEvMemMid : evState.mem = sMid.mem := by
    have h1 : sLoad.mem = sMid.mem := by
      have hBumpsMem : ∀ (l : List Nat) (u : State), (BtiStep.bumpsState l u).mem = u.mem := by
        intro l; induction l with | nil => intro _; rfl | cons _ _ ih => intro u; exact ih _
      rw [show sLoad.mem = sAfterDec.mem from hSkipMem _ _,
          show sAfterDec.mem = sMid.mem from hBumpsMem _ _]
    exact hEvMemL.trans h1
  have hEvTagsMid : evState.tags = sMid.tags := by
    have hSkipTags : ∀ (l : List Nat) (u : State), (skipState l u).tags = u.tags := by
      intro l; induction l with | nil => intro _; rfl | cons _ _ ih => intro u; exact ih _
    have hBumpsTags : ∀ (l : List Nat) (u : State), (BtiStep.bumpsState l u).tags = u.tags := by
      intro l; induction l with | nil => intro _; rfl | cons _ _ ih => intro u; exact ih _
    have h1 : sLoad.tags = sMid.tags := by
      rw [show sLoad.tags = sAfterDec.tags from hSkipTags _ _,
          show sAfterDec.tags = sMid.tags from hBumpsTags _ _]
    exact hEvTagsL.trans h1
  have hRecMid : Exception.Iesb.Receipt
      { Exception.Iesb.entrySub with spe := Exception.Iesb.entrySub.spe ++ (d.witness.effects.writes ++ [.bInt .SEE]) }
      1#2 rec s.regs._PC 0 sMid tEntry := by
    obtain ⟨q, dr, hq, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hRecEntry
    have hqS := entryQ_reads_dataAbort_of_see hRecKind hReadyMid.aarch64 hReadyMid.el0 hEvSeeMid hq
    have hFpS : (Exception.entryFootprint 1#2 (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
        (Exception.Iesb.entrySub.spe ++ (d.witness.effects.writes ++ [.bInt .SEE])))).restore sMid.regs tEntry.regs = sMid.regs := by
      have hAssoc : Exception.entryFootprint 1#2 (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
          (Exception.Iesb.entrySub.spe ++ (d.witness.effects.writes ++ [.bInt .SEE]))) =
          Exception.entryFootprint 1#2 (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++ Exception.Iesb.entrySub.spe) ++
          (d.witness.effects.writes ++ [.bInt .SEE]) := by
        simp [Exception.entryFootprint, List.append_assoc]
      rw [hAssoc, restore_append]
      have hNotSee : Loc.bInt .SEE ∉ Exception.entryFootprint 1#2
          (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++ Exception.Iesb.entrySub.spe) := by decide
      have hBase : (Exception.entryFootprint 1#2 (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++ Exception.Iesb.entrySub.spe)).restore sMid.regs tEntry.regs =
          Register.SEE.set LdrImmU.form.seeIndex sMid.regs := by
        rw [← restore_see_source _ hNotSee LdrImmU.form.seeIndex sMid.regs tEntry.regs, ← hEvSeeMid]
        exact h6
      rw [hBase]
      exact restore_see_mem _ (by simp) LdrImmU.form.seeIndex sMid.regs
    have hPsS : tEntry.regs.PSTATE = { Exception.entryPState q 1#2 sMid.regs.PSTATE with
        N := sMid.regs.PSTATE.N, Z := sMid.regs.PSTATE.Z, C := sMid.regs.PSTATE.C, V := sMid.regs.PSTATE.V } := by
      have hpEq : evState.regs.PSTATE = sMid.regs.PSTATE := by rw [hEvSeeMid]; rfl
      rwa [hpEq] at h3
    exact ⟨q, dr, hqS, h1, h2, hPsS, h4, h5, hFpS, h7.trans hEvMemMid, h8.trans hEvTagsMid⟩
  have hExcOutFrom : ExceptionOutcomeFrom (d.witness.effects.writes ++ [.bInt .SEE]) .dataAbort sMid tEntry := by
    rw [exceptionOutcomeFrom_iff]
    refine ⟨1#2, rec, s.regs._PC, 0, Or.inl rfl, hClass.symm, hElEntry, hRecMid, fun _ => ?_⟩
    exact takeException_far_dataAbort 1#2 (Or.inl rfl) rec hRecKind s.regs._PC 0 evState hCtxEv hQuietEv tEntry hTakenS
  have hCallW : callWrites d.witness.effects.calls = [] := by
    change callWrites LdrImmU.witness.effects.calls = []; decide
  have hSyncTaken : SyncEntry real invLdr s t .dataAbort :=
    SyncEntry.taken .dataAbort sFetch sMid sMid tEntry drawn witLdrWord d cCase
      hReachExec ⟨hcMem, hcCtx, Or.inl ⟨hClassEq, rfl⟩⟩ hProgRun
      (by rw [hCallW, List.append_nil]; exact exceptionOutcomeTaken_of_from hExcOutFrom) hSyncEnd
  have hCycleExc : CycleExc real invLdr s t .dataAbort := by
    rw [cycleExc_iff]; exact Or.inr hSyncTaken
  -- 17. _EDSCR.STATUS ∈ [1#6, 2#6] at t
  have hEdscr : (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
    have hEdT : t.regs.bank_BitVec_32 ._EDSCR = sMid.regs.bank_BitVec_32 ._EDSCR := by
      rw [hEdFinal]; have := hEdEntry; unfold edscrProj at this; rw [hEvSeeMid] at this; exact this
    have hStMid : (sMid.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
      obtain ⟨w, hw, _, _, hst⟩ := hStepMid.off.noHalt.edscr
      have hwEq : w = Exception.edscrB sMid.regs := by
        have hr := hw sMid (Exception.same_refl' sMid)
        obtain ⟨u, hu, _⟩ := hr
        rw [Exception.edscr_read_run] at hu; injection hu with h _; exact h.symm
      rw [hwEq] at hst
      have h06 : (Exception.edscrB sMid.regs).extractLsb' 0 6 = (sMid.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 := by
        unfold Exception.edscrB
        change (Sail.BitVec.updateSubrange (sMid.regs.bank_BitVec_32 ._EDSCR) 30 29 _).extractLsb' 0 6 = _
        have hlt : ∀ (a : BitVec 32) (b : BitVec 2),
            (Sail.BitVec.updateSubrange a 30 29 b).extractLsb' 0 6 = a.extractLsb' 0 6 := by
          intro a b; ext i hi
          match i, hi with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
            simp (config := {decide := true}) [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
              BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]
        exact hlt _ _
      rw [← h06]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hst with h1 | h2
      · exact Or.inl (by simpa [_get_EDSCR_Type_STATUS, Sail.BitVec.extractLsb, BitVec.extractLsb] using h1)
      · exact Or.inr (by simpa [_get_EDSCR_Type_STATUS, Sail.BitVec.extractLsb, BitVec.extractLsb] using h2)
    change (t.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
    rw [hEdT]; exact hStMid
  -- 18. FetchTranslationOutcome and invLdr coverage on witStateLdr
  have hFetchAltsOk : ∀ alt ∈ (Translate.translate witLdrCfg (Translate.memOf s) (Translate.accessOf witLdrAcc true) s.regs._PC).alts,
      ∃ a g p, alt.outcome = .ok 0x4000 a g p ∧ alt.update = none := by
    rw [witLdrAccess, show Translate.memOf s = fun a => (lookupEntries witLdrEntries a).getD 0#8 from memOf_witLdr]
    have hAll : (Translate.translate witLdrCfg (fun a => (lookupEntries witLdrEntries a).getD 0#8)
        fetchAccess 0x4000#64).alts.all (fun alt => match alt.outcome with
          | .ok pa _ _ _ => pa == 0x4000 && alt.update.isNone
          | .fault _ _ => false) = true := by decide +kernel
    intro alt halt
    have h1 := List.all_eq_true.1 hAll alt halt
    cases ho : alt.outcome with
    | fault _ _ => rw [ho] at h1; cases h1
    | ok pa a g p =>
      rw [ho] at h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      have hpa : pa = 0x4000 := h1.1
      have hupd : alt.update = none := by cases hu : alt.update with | none => rfl | some v => rw [hu] at h1; simp at h1
      exact ⟨a, g, p, hpa ▸ rfl, hupd⟩
  have hFetchNonempty : (Translate.translate witLdrCfg (Translate.memOf s) (Translate.accessOf witLdrAcc true) s.regs._PC).alts ≠ [] := by
    rw [witLdrAccess, show Translate.memOf s = fun a => (lookupEntries witLdrEntries a).getD 0#8 from memOf_witLdr]
    decide +kernel
  have htr : FetchTranslationOutcome s s.regs._PC witLdrCfg witLdrAcc := by
    refine FetchTranslationOutcome.mapped witLdr_inScope ⟨witRegsLdr_feat_lse2, hNoMte2, by decide +kernel⟩ ?_
    intro alt halt
    obtain ⟨a, g, p, hok, hupd⟩ := hFetchAltsOk alt halt
    refine ⟨0x4000, a, g, p, hok,
      fun i hi => by match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide,
      by decide, fun i hi => ?_⟩
    rw [hupd]
    show ((insertEntries witLdrEntries ∅)[0x4000 + i]?).isSome = true
    rw [insertEntries_getElem?_empty]
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide
  have hReadWord : readWordLE s.mem 0x4000 = witLdrWord := by
    unfold readWordLE s witStateLdr witMemLdr
    simp only [Std.ExtHashMap.getD_eq_getD_getElem?, insertEntries_getElem?_empty]
    decide +kernel
  have hCov1 : ∀ alt ∈ (Translate.translate witLdrCfg (Translate.memOf s) (Translate.accessOf witLdrAcc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ f, classifyForm (readWordLE (Translate.applyUpdate witLdrCfg.ee s.mem alt.update) pa) = some f →
          (invLdr f).isSome = true := by
    intro alt halt pa a g p hok f hf
    obtain ⟨_, _, _, hok', hupd⟩ := hFetchAltsOk alt halt
    rw [hok'] at hok; injection hok with hpa _ _ _
    rw [← hpa, hupd] at hf
    change classifyForm (readWordLE s.mem 0x4000) = some f at hf
    rw [hReadWord, witLdrWord_classifyForm] at hf
    injection hf with hfEq; subst hfEq; rfl
  have hCov2 : ∀ alt ∈ (Translate.translate witLdrCfg (Translate.memOf s) (Translate.accessOf witLdrAcc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        classifyForm (readWordLE (Translate.applyUpdate witLdrCfg.ee s.mem alt.update) pa) ≠ none := by
    intro alt halt pa a g p hok
    obtain ⟨_, _, _, hok', hupd⟩ := hFetchAltsOk alt halt
    rw [hok'] at hok; injection hok with hpa _ _ _
    rw [← hpa, hupd]
    change classifyForm (readWordLE s.mem 0x4000) ≠ none
    rw [hReadWord, witLdrWord_classifyForm]; intro h; cases h
  have hNoFetchFault : ¬(∃ k lvl, ∀ alt ∈ (Translate.translate witLdrCfg (Translate.memOf s) (Translate.accessOf witLdrAcc true) s.regs._PC).alts,
      alt.outcome = .fault k lvl) := by
    rintro ⟨k, lvl, hall⟩
    cases halts : (Translate.translate witLdrCfg (Translate.memOf s) (Translate.accessOf witLdrAcc true) s.regs._PC).alts with
    | nil => exact hFetchNonempty halts
    | cons alt _ =>
      have hmem : alt ∈ (Translate.translate witLdrCfg (Translate.memOf s) (Translate.accessOf witLdrAcc true)
          s.regs._PC).alts := by rw [halts]; exact List.mem_cons_self
      obtain ⟨_, _, _, hok, _⟩ := hFetchAltsOk alt hmem
      rw [hall alt hmem] at hok; cases hok
  refine ⟨invLdr, s, witLdrCfg, witLdrAcc, hready, rfl, witLdrAcc_eq, htr, hCov1, hCov2, ?_, t, hTop, hSyncTaken⟩
  rw [s3Conclusion_iff]
  exact ⟨(fun err u h => by rw [hTop] at h; cases h),
    ⟨t, hTop, CycleOutcome.exc .dataAbort hCycleExc,
      (fun hf => absurd hf hNoFetchFault), hEdscr⟩⟩


end IsaWitness.Std.Cycle.Proof
end
