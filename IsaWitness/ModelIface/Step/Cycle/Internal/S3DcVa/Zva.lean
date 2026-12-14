/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3Zva
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Leaves1
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.DebugOff

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3Zva

namespace IsaWitness.ModelIface.Step.S3Zva
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem bind_okS {α β : Type} {x : SailM α} {k : α → SailM β} {s s' : State} {a : α}
    (h : x s = .ok a s') : (x >>= k) s = k a s' := by
  show EStateM.bind x k s = k a s'
  simp only [EStateM.bind, h]

private theorem skipState_mem_dz (ks : List Nat) (s : State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)

private theorem skipState_tags_dz (ks : List Nat) (s : State) : (skipState ks s).tags = s.tags := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)

private theorem skipState_append_dz (xs ys : List Nat) (s : State) :
    skipState (xs ++ ys) s = skipState ys (skipState xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (bumpState x s)

private theorem genMpamCurDCZero_run (r : Regs) (s : State) (hs : s.regs = r)
    (h0 : r.PSTATE.EL = EL0) (h32 : noAArch32Above r) (h64 : featureAt r .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid r) (hn : r.PSTATE.nRW = 0#1) :
    GenMPAMcurEL .AccessType_DCZero s =
      .ok (Mem.mpamGPR0 r) (skipState (Mem.mpamGPR0Sites r) s) := by
  have heq : GenMPAMcurEL .AccessType_DCZero = GenMPAMcurEL .AccessType_GPR := by
    funext t; unfold GenMPAMcurEL GenMPAMatEL; rfl
  rw [heq]
  exact Mem.genMpamCur_run r s hs h0 h32 h64 hv hn

private theorem newAccDescDCZero_run (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    ∃ ad, NewAccDesc .AccessType_DCZero s =
      .ok ad (skipState (Mem.accSites s.regs) (bumpState 769 s)) := by
  let s1 := bumpState 769 s
  let t1 := skipState (Mem.security0Sites s.regs) s1
  have ht1 : t1.regs = s.regs := by simp [t1, s1, skipState_regs, bumpState]
  apply Exists.intro
  unfold NewAccDesc
  simp only [bind_assoc]
  refine (bind_okS (occLabel_run 769 s)).trans ?_
  refine (bind_okS (Mem.adDraw_eq s)).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (Mem.securityStateAtEL_run' _ h0 s1 h32 hv)).trans ?_
  refine (bind_okS (genMpamCurDCZero_run s.regs t1 ht1 h0 h32 h64 hv hn)).trans ?_
  simp only [Mem.accSites, skipState_append_dz, pure, EStateM.pure]
  rfl

private theorem createAccDescDCZero_same (ta tc : Bool) (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1)
    (htme : featureAt s.regs .FEAT_TME = false) :
    ∃ ad t, CreateAccDescDCZero ta tc s = .ok ad t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  obtain ⟨ad, h⟩ := newAccDescDCZero_run s h0 h32 h64 hv hn
  let t := skipState (Mem.accSites s.regs) (bumpState 769 s)
  have htr : t.regs = s.regs := by simp only [t, skipState_regs]; rfl
  have hT : HaveTME () t = .ok false t := by rw [HaveTME, feature_run, htr, htme]
  have hrun : ∃ ad', CreateAccDescDCZero ta tc s = .ok ad' t := by
    unfold CreateAccDescDCZero
    rw [bind_okS h]
    simp only [bind, EStateM.bind,
      show HaveTME () (skipState (Mem.accSites s.regs) (bumpState 769 s)) =
        .ok false (skipState (Mem.accSites s.regs) (bumpState 769 s)) from hT,
      Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
    exact ⟨_, rfl⟩
  obtain ⟨ad', hrun⟩ := hrun
  exact ⟨ad', t, hrun, htr, skipState_mem_dz _ _, skipState_tags_dz _ _⟩

private theorem execInvW_featureAt_eq {W : Footprint} {sX u : State} (hu : ExecInvW W sX u)
    (f : Feature) : featureAt u.regs f = featureAt sX.regs f := by
  have hF : sX.regs.FeatureImpl = u.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (hu.1.2 (.field .FeatureImpl) (by unfold Exception.Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  unfold featureAt; rw [hF]

private theorem edeccr_read_run_zva (t : State) :
    EDECCR_read () t = .ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t := rfl

private theorem execInvW_of_takenInv {W : Footprint} {sX s t : State}
    (hs : ExecInvW W sX s) (hr : t.regs = s.regs) (hT : Cycle.TakenInv sX t) :
    ExecInvW W sX t := by
  obtain ⟨⟨⟨hCER, hEF, hKmc, hIT, hCfg, _⟩, hAgree⟩, hRes⟩ := hs
  have hUserT : Debug.UserCtx t :=
    ⟨by rw [hr]; exact hCER.1.user.el0, by rw [hr]; exact hCER.1.user.aarch64,
     by rw [hr]; exact hCER.1.user.noAArch32Above,
     by rw [hr]; exact hCER.1.user.securityEncoding,
     by rw [hr]; exact hCER.1.user.aa64el0, by rw [hr]; exact hCER.1.user.pmuCounters⟩
  have hNST : NonSecureCycle t.regs := by rw [hr]; exact hCER.2
  have hKmcT : KernelMaintainedCfg t.regs := by rw [hr]; exact hKmc
  have hSRt : CycleExecReady t :=
    ⟨{ off := ⟨by rw [hr]; exact hCER.1.off.mdscr,
        by
          obtain ⟨w, hedscr, hde, tda, st⟩ := hCER.1.off.noHalt.edscr
          obtain ⟨t0, h0, _⟩ := hedscr s ⟨rfl, rfl, rfl, rfl⟩
          rw [Exception.edscr_read_run s] at h0
          have hw : Exception.edscrB s.regs = w := (EStateM.Result.ok.inj h0).1
          obtain ⟨t1, h1, _⟩ := hCER.1.off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
          rw [edeccr_read_run_zva s] at h1
          have hze : Sail.BitVec.updateSubrange (Register._EDECCR.get s.regs) 31 0
              (BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32) = 0#32 :=
            (EStateM.Result.ok.inj h1).1
          exact ⟨⟨w, fun u hu =>
              ⟨u, by rw [Exception.edscr_read_run u, hu.1, hr, hw], rfl, rfl, rfl, rfl⟩,
              hde, tda, st⟩,
            fun u hu => ⟨u, by rw [edeccr_read_run_zva u, hu.1, hr, hze], rfl, rfl, rfl, rfl⟩,
            by rw [hr]; exact hCER.1.off.noHalt.edecr⟩,
        speOff_of_regs hUserT hNST hKmcT,
        by rw [hr]; exact hCER.1.off.speIdle,
        brbeOff_of_regs hUserT hNST hKmcT⟩,
       user := hUserT,
       cycle := by rw [hr]; exact hCER.1.cycle,
       btt := by rw [hr]; exact hCER.1.btt },
     hNST⟩
  have hCfgT : ∀ va, Translate.cfgAt t va = Translate.cfgAt sX va := fun va =>
    (Translate.Proof.cfgAt_regs_only s t va hr).trans (hCfg va)
  exact ⟨⟨⟨hSRt, by rw [hr]; exact hEF, hKmcT, by rw [hr]; exact hIT, hCfgT, hT⟩,
    by rw [hr]; exact hAgree⟩, by rw [hr]; exact hRes⟩

private theorem storeBytes_isSome {n : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat)
    (v : BitVec (8 * n)) (a : Nat) (h : (m.get? a).isSome) :
    ((Mem.Store.storeBytes m pa v).get? a).isSome := by
  have hfold : ∀ (ps : List (Nat × BitVec 8)) (m0 : Std.ExtHashMap Nat (BitVec 8)),
      (m0.get? a).isSome →
      ((ps.foldl (fun acc p => acc.insert p.1 p.2) m0).get? a).isSome := by
    intro ps
    induction ps with
    | nil => intro m0 hm0; exact hm0
    | cons p ps ih =>
      intro m0 hm0
      refine ih _ ?_
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · rwa [← Std.ExtHashMap.get?_eq_getElem?]
  exact hfold _ m h

private theorem takenInv_page {s e e' : State} (hB : Cycle.DataMemoryBacked s)
    (hI : Cycle.TakenInv s e)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access}
    (hcfg : Translate.cfgAt s va = some c) (hf : acc.fetch = false) (hw : acc.write = true)
    {alt : Translate.Alt} (halt : alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts)
    {pa : Nat} {attrs : Translate.Attrs} {nG gp : Bool}
    (hok : alt.outcome = .ok pa attrs nG gp) (htags : e'.tags = e.tags)
    (hmem : ∀ a, e'.mem.get? a ≠ e.mem.get? a → a / 4096 = pa / 4096)
    (hdom' : ∀ a, (e.mem.get? a).isSome → (e'.mem.get? a).isSome) :
    Cycle.TakenInv s e' := by
  obtain ⟨htag, hloc, hflag, hdom⟩ := hI
  refine ⟨htags.trans htag, fun a ha => ?_, fun va' c' acc' hc' d hd => ?_,
    fun a ha => hdom' a (hdom a ha)⟩
  · by_cases he : e'.mem.get? a = e.mem.get? a
    · exact hloc a (he ▸ ha)
    · exact .inl ⟨va, c, acc, hcfg, hw, alt, halt, pa, attrs, nG, gp, hok, hmem a he⟩
  · have hprot := hB.tablesProtected va c hcfg acc hf hw alt halt pa attrs nG gp hok
      va' c' hc' acc' d hd
    unfold Cycle.pageBase at hprot
    have hsame : Translate.readDesc (Translate.memOf e') c'.ee d =
        Translate.readDesc (Translate.memOf e) c'.ee d := by
      have hbyte : ∀ i, i < 8 → Translate.memOf e' (d + i) = Translate.memOf e (d + i) := by
        intro i hi
        unfold Translate.memOf
        have heq : e'.mem.get? (d + i) = e.mem.get? (d + i) := by
          apply Classical.byContradiction
          intro hne
          have := hmem (d + i) hne
          omega
        rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
          ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, heq]
      unfold Translate.readDesc
      simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldl,
        hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
        hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]
    rw [hsame]
    exact hflag va' c' acc' hc' d hd

private theorem zvaByte_store {W : Footprint} {sX : State} (hB : Cycle.DataMemoryBacked sX)
    {s : State} (hs : ExecInvW W sX s) (ad : AddressDescriptor)
    (acc : AccessDescriptor) (hok : ZvaByteOKS sX ad.paddress.address) :
    ∃ st t, PhysMemWrite ad 1 acc none (Zeros (n := 8)) s = .ok st t ∧ IsFault__2 st = false ∧
      ExecInvW W sX t := by
  obtain ⟨hU, va, c, a, hcfg, hf, hw, alt, halt, pa, attrs, nG, gp, hO, hpg⟩ := hok
  obtain ⟨st, t, hrun, hF, hmem, hr, -, -, -, htg, -⟩ :=
    Mem.Store.physMemWrite_run ad 1 acc (Zeros (n := 8)) s (by simp) hU
  refine ⟨st, t, hrun, hF, execInvW_of_takenInv hs hr ?_⟩
  have hTs : Cycle.TakenInv sX s := hs.1.1.2.2.2.2.2
  refine takenInv_page hB hTs hcfg hf hw halt hO htg (fun x hx => ?_) (fun x hx => ?_)
  · by_cases hx0 : x = ad.paddress.address.toNat
    · rw [hx0]; exact hpg
    · exfalso
      apply hx
      rw [hmem, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?]
      exact Mem.Store.storeBytes_getElem?_out s.mem _ _ x (fun i hi he => hx0 (by omega))
  · rw [hmem]
    exact storeBytes_isSome s.mem _ _ x hx

private theorem stepOK_bind_ok {α β : Type} {Is Iw E : State → Prop}
    {x : SailM α} {k : α → SailM β} {s s' : State} {a : α}
    (hx : x s = .ok a s') (hk : StepOK Is Iw E (k a s')) :
    StepOK Is Iw E ((x >>= k) s) := by
  rw [bind_okS hx]; exact hk

private theorem stepOK_bind_err {α β : Type} {Is Iw E : State → Prop}
    {x : SailM α} {k : α → SailM β} {s s' : State} {e : Sail.Error exception}
    (hx : x s = .error e s')
    (he : StepOK Is Iw E (.error e s' : EStateM.Result (Sail.Error exception) State Unit)) :
    StepOK Is Iw E ((x >>= k) s) := by
  have hbe : (x >>= k) s = .error e s' := by
    show EStateM.bind x k s = .error e s'
    simp only [EStateM.bind, hx]
  rw [hbe]; cases e <;> exact he

private theorem stepOK_forIn {β γ : Type} {Is Iw E : State → Prop} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (k : β → SailM γ)
    (P : Int → β → State → Prop) (s0 : State) (h0 : P range.start init s0)
    (hstep : ∀ i b s, i ∈ range → P i b s →
      ∃ b' s', body i b s = .ok (.yield b') s' ∧ P (i + range.step) b' s')
    (hdone : ∀ i b s, P i b s → StepOK Is Iw E (k b s)) :
    StepOK Is Iw E ((forIn range init body >>= k) s0) := by
  suffices H : ∀ (b : β) (idx : Int) (al : _) (s : State), P idx b s →
      ∃ b' t i', IntRange.forIn'.loop range (fun i _ b => body i b) b idx al s = .ok b' t ∧
        P i' b' t by
    obtain ⟨b', t, i', hrun, hP⟩ := H init range.start (by simp) s0 h0
    have hrun' : (forIn range init body : SailM β) s0 = .ok b' t := hrun
    rw [bind_okS hrun']
    exact hdone i' b' t hP
  intro b idx al
  induction b, idx, al using IntRange.forIn'.loop.induct range with
  | case1 b idx al mem ih =>
    intro s hs
    obtain ⟨b', t, hb, hP⟩ := hstep idx b s mem hs
    obtain ⟨b'', t', i', hr, hP'⟩ := ih b' t hP
    refine ⟨b'', t', i', ?_, hP'⟩
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true mem)]
    rw [bind_okS hb]
    exact hr
  | case2 b idx al out =>
    intro s hs
    refine ⟨b, s, idx, ?_, hs⟩
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false out)]
    rfl

private theorem zvaSize_eq (r : Regs) :
    zvaSizeS r = 4 * 2 ^ (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat := by
  unfold zvaSizeS
  have h1 : (4 *i (2 ^i (BitVec.toNat (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r))))) =
      ((4 * 2 ^ (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat : Nat) : Int) := by
    change (4 : Int) * ((2 : Int) ^ _) = _
    push_cast; rfl
  rw [h1]
  rfl

private theorem dataMemZero_stepOK {W : Footprint} {sX : State} {Iw E : State → Prop}
    (hB : Cycle.DataMemoryBacked sX)
    (hNoMte2 : featureAt sX.regs .FEAT_MTE2 = false)
    (hAbort : ∀ u va fault before, ExecInvW W sX u →
      Exception.TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      before.regs = u.regs → before.tags = u.tags → Cycle.TakenInv sX before →
      ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
        E final)
    (hT : DcZeroTrContract W sX Iw E) (hS : ZvaStoreFrameS W sX)
    (regval : BitVec 64) (acc : AccessDescriptor) (t1 : State) (hu1 : ExecInvW W sX t1)
    (hdesc : DcZeroDescS t1.regs acc) :
    StepOK (ExecInvW W sX) Iw E
      (AArch64_DataMemZero regval (Align_bits regval ↑(zvaSizeS t1.regs)) acc
        (↑(zvaSizeS t1.regs)) t1) := by
  have hMteS : ∀ s, ExecInvW W sX s → HaveMTE2Ext () s = .ok false s := fun s hs => by
    rw [HaveMTE2Ext, feature_run, (execInvW_featureAt_eq hs _).trans hNoMte2]
  have hTmeS : ∀ s, ExecInvW W sX s → HaveTME () s = .ok false s := fun s hs => by
    rw [HaveTME, feature_run, (execInvW_featureAt_eq hs _).trans
      ((execInvW_featureAt_eq hu1 _).symm.trans hu1.1.1.2.1.1.2.1)]
  let t2 := bumpState 1677 t1
  have hu2 : ExecInvW W sX t2 := sI_same t1 t2 rfl rfl rfl hu1
  have hdesc2 : DcZeroDescS t2.regs acc := hdesc
  unfold AArch64_DataMemZero
  refine stepOK_bind_ok (s' := t2) rfl ?_
  refine stepOK_bind_ok (a := false) (s' := t2) (by rw [bind_okS (hMteS t2 hu2)]; rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine stepOK_bind_ok (a := false) (s' := t2) (by rw [bind_okS (hMteS t2 hu2)]; rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  have hO := hT acc (Align_bits regval ↑(zvaSizeS t1.regs)) ↑(zvaSizeS t1.regs) t2 hu2 hdesc2
  rcases hTr : AArch64_TranslateAddress (Align_bits regval ↑(zvaSizeS t1.regs)) acc true
      ↑(zvaSizeS t1.regs) t2 with ⟨md, t3⟩ | ⟨e, t3⟩
  · obtain ⟨hok, hfault⟩ := hO.1 md t3 hTr
    refine stepOK_bind_ok hTr ?_
    cases hF : IsFault md
    · have hu3 := hok hF
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      refine stepOK_bind_ok (hTmeS t3 hu3) ?_
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      have hbytes := hS acc regval t2 md t3 hu2 hdesc2 hTr hF
      rw [bind_assoc]
      refine stepOK_forIn _ _ _ _
        (fun i b s => ExecInvW W sX s ∧ 0 ≤ i ∧
          b.1.paddress.address = md.paddress.address + BitVec.ofNat 56 i.toNat)
        t3 ⟨hu3, by simp, by simp⟩ ?_ ?_
      · intro i b s hi hP
        obtain ⟨md', ms'⟩ := b
        obtain ⟨hs, hi0, haddr⟩ := hP
        simp only at haddr
        have hilt : i.toNat < zvaSizeS t1.regs := by
          simp [Membership.mem] at hi; omega
        have hbyte : ZvaByteOKS sX md'.paddress.address := by rw [haddr]; exact hbytes _ hilt
        obtain ⟨st, t, hw, hF2, ht⟩ := zvaByte_store hB hs md' acc hbyte
        refine ⟨({ md' with paddress :=
            { md'.paddress with address := BitVec.addInt md'.paddress.address 1 } }, st),
          t, ?_, ht, by dsimp only; omega, ?_⟩
        · dsimp only
          refine (bind_okS (a := false) (s' := s) ?_).trans ?_
          · rw [bind_okS (hMteS s hs)]; rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine (bind_okS hw).trans ?_
          simp only [hF2, Bool.false_eq_true, ↓reduceIte]
          rfl
        · show BitVec.addInt md'.paddress.address 1 =
            md.paddress.address + BitVec.ofNat 56 (i + 1).toNat
          rw [haddr, show (i + 1).toNat = i.toNat + 1 by omega, BitVec.ofNat_add]
          show md.paddress.address + BitVec.ofNat 56 i.toNat + BitVec.ofInt 56 1 = _
          rw [BitVec.add_assoc]
          rfl
      · intro _ _ _ hP
        simp only [pure_bind]
        exact hP.1
    · obtain ⟨shape, data, hregs, htags, hInv⟩ := hfault hF
      have hab : ∀ r, ∃ final, AArch64_Abort r md.fault t3 =
          .error (.User (.Error_ExceptionTaken ())) final ∧ E final := fun r =>
        hAbort t2 r md.fault t3 hu2 shape data hregs htags hInv
      have hD : IsDebugException md.fault t3 =
          .ok (md.fault.statuscode == Fault.Fault_Debug) t3 := by
        have hne : (md.fault.statuscode != Fault.Fault_None) = true := hF
        unfold IsDebugException
        simp only [ArmFull.assert, PreSail.assert, hne, ↓reduceIte, pure_bind]
        rfl
      cases hdb : (md.fault.statuscode == Fault.Fault_Debug)
      · obtain ⟨final, hab', hE⟩ := hab regval
        refine stepOK_bind_err (e := .User (.Error_ExceptionTaken ())) (s' := final) ?_ ⟨rfl, hE⟩
        rw [bind_okS hD]; simp only [hdb, Bool.false_eq_true, ↓reduceIte]; exact hab'
      · obtain ⟨final, hab', hE⟩ := hab (Align_bits regval ↑(zvaSizeS t1.regs))
        refine stepOK_bind_err (e := .User (.Error_ExceptionTaken ())) (s' := final) ?_ ⟨rfl, hE⟩
        rw [bind_okS hD]; simp only [hdb, ↓reduceIte]; exact hab'
  · exact stepOK_bind_err hTr (hO.2 e t3 hTr)

private theorem memZero_stepOK {W : Footprint} {sX : State} {Iw E : State → Prop}
    (hB : Cycle.DataMemoryBacked sX)
    (hNoMte2 : featureAt sX.regs .FEAT_MTE2 = false)
    (hZB : ∀ u, ExecInvW W sX u → ZeroBlockWellFormed u.regs)
    (hAbort : ∀ u va fault before, ExecInvW W sX u →
      Exception.TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      before.regs = u.regs → before.tags = u.tags → Cycle.TakenInv sX before →
      ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
        E final)
    (hT : DcZeroTrContract W sX Iw E) (hS : ZvaStoreFrameS W sX)
    (regval : BitVec 64) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (AArch64_MemZero regval .CacheType_Data) := fun u hu => by
  have uc := hu.1.1.1.1.user
  have hTme : featureAt u.regs .FEAT_TME = false := hu.1.1.2.1.1.2.1
  have hMte : featureAt u.regs .FEAT_MTE2 = false := (execInvW_featureAt_eq hu _).trans hNoMte2
  obtain ⟨acc, t1, hacc, hr1, hm1, ht1⟩ := createAccDescDCZero_same false true u uc.el0
    uc.noAArch32Above uc.aa64el0 uc.securityEncoding uc.aarch64 hTme
  have hu1 : ExecInvW W sX t1 := sI_same u t1 hr1 hm1 ht1 hu
  have hzb := hZB u hu
  have hsz : zvaSizeS u.regs =
      Int.toNatChecked
        (4 * 2 ^ ((_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get u.regs)).toNat : Int)) := rfl
  have hA : (zvaSizeS u.regs ≤b MAX_ZERO_BLOCK_SIZE) = true := by
    have h1 := hzb.1
    rw [zvaSize_eq]
    exact decide_eq_true (by simpa [MAX_ZERO_BLOCK_SIZE] using h1)
  unfold AArch64_MemZero
  rw [bind_okS (x := (readReg Register.DCZID_EL0 : SailM (BitVec 64))) (s' := u)
    (a := Register.DCZID_EL0.get u.regs) rfl]
  dsimp only
  rw [← hsz]
  simp only [hA, ArmFull.assert, PreSail.assert, ↓reduceIte, pure_bind]
  rw [bind_okS (show HaveMTE2Ext () u = .ok false u by rw [HaveMTE2Ext, feature_run, hMte])]
  simp only [Bool.false_eq_true, ↓reduceIte,
    show (CacheType.CacheType_Data == CacheType.CacheType_Tag ||
      CacheType.CacheType_Data == CacheType.CacheType_Data_Tag) = false from rfl,
    show (CacheType.CacheType_Data == CacheType.CacheType_Data) = true from rfl]
  rw [bind_okS hacc]
  simp only [Bool.true_or, ↓reduceIte]
  have e : zvaSizeS t1.regs = zvaSizeS u.regs := by rw [hr1]
  rw [← e]
  exact dataMemZero_stepOK hB hNoMte2 hAbort hT hS regval acc t1 hu1 ⟨u, t1, hr1.symm, hacc⟩

/-- EL0 `DC ZVA` leaf (`DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc`) satisfies `StepOK`. -/
theorem zva_leaf_pf {W : Footprint} {sX : State} {Iw E : State → Prop}
    (hB : Cycle.DataMemoryBacked sX)
    (hNoMte2 : featureAt sX.regs .FEAT_MTE2 = false)
    (hZB : ∀ u, ExecInvW W sX u → ZeroBlockWellFormed u.regs)
    (hAbort : ∀ u va fault before, ExecInvW W sX u →
      Exception.TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      before.regs = u.regs → before.tags = u.tags → Cycle.TakenInv sX before →
      ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
        E final)
    (hTrap : ∀ u target, ExecInvW W sX u →
      (target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) →
      ∃ final,
        AArch64_SystemAccessTrap target 24 u = .error (.User (.Error_ExceptionTaken ())) final ∧
        E final)
    (hT : DcZeroTrContract W sX Iw E) (hS : ZvaStoreFrameS W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm t) := by
  unfold DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc
  have hMZ : ∀ rv, G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (AArch64_MemZero rv .CacheType_Data) :=
    memZero_stepOK hB hNoMte2 hZB hAbort hT hS
  refine g_readPSTATE_el0 (fun _ hEL => ?_)
  cases hel2 : SimdAccess.el2At sX.regs
  · repeat' first
      | dc_let
      | dc_bind_let
      | (dc_bind_head Bind.bind; refine g_bind_assoc ?_)
      | (dc_bind_head ite; refine g_bind_ite ?_ ?_)
      | (dc_bind_head ArmFull.readReg;
         first
         | (refine g_readPSTATE_el0 (fun _ hEL => ?_))
         | (refine g_bind (Is := ExecInvW W sX) (g_of_ps (ps_readReg _)) (fun _ => ?_)))
      | (dc_bind_head EL2Enabled;
         refine g_bind_el2_false hel2 ?_;
         try simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte])
      | (dc_bind_head Pure.pure;
         refine g_bind_pure ?_;
         try simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte])
      | (dc_head Bind.bind; refine g_bind (Is := ExecInvW W sX) ?_ (fun _ => ?_))
      | (dc_head ite;
         first
         | (refine g_ite_pos ?_ ?_; focus (simp only [hEL, EL0, EL1, EL2, EL3]; decide))
         | (refine g_ite_neg ?_ ?_; focus (simp only [hEL, EL0, EL1, EL2, EL3]; decide))
         | (refine g_ite _ ?_ ?_))
      | (dc_head Pure.pure; exact g_pure _ (fun _ h => h))
      | (dc_head ArmFull.readReg; exact g_of_ps (ps_readReg _))
      | (dc_head EL2Enabled; exact g_of_ps ps_el2Enabled)
      | (dc_head IsFeatureImplemented; exact g_of_ps (ps_isFeatureImplemented _))
      | (dc_head HaveEL; exact g_of_ps (ps_haveEL _))
      | (dc_head X_read; exact g_xRead64 _ ht)
      | (dc_head AArch64_MemZero; exact hMZ _)
      | (dc_head AArch64_SystemAccessTrap; exact g_sysTrap24_el1 hTrap)
  · repeat' first
      | dc_let
      | (dc_bind_head ArmFull.readReg;
         first
         | (refine g_readPSTATE_el0 (fun _ hEL => ?_))
         | (refine g_bind (Is := ExecInvW W sX) (g_of_ps (ps_readReg _)) (fun _ => ?_)))
      | (dc_bind_head Pure.pure; refine g_bind_pure ?_)
      | (dc_head Bind.bind; refine g_bind (Is := ExecInvW W sX) ?_ (fun _ => ?_))
      | (dc_head ite;
         first
         | (refine g_ite_pos ?_ ?_; focus (simp only [hEL, EL0, EL1, EL2, EL3]; decide))
         | (refine g_ite_neg ?_ ?_; focus (simp only [hEL, EL0, EL1, EL2, EL3]; decide))
         | (refine g_ite _ ?_ ?_))
      | (dc_head Pure.pure; exact g_pure _ (fun _ h => h))
      | (dc_head ArmFull.readReg; exact g_of_ps (ps_readReg _))
      | (dc_head EL2Enabled; exact g_of_ps ps_el2Enabled)
      | (dc_head IsFeatureImplemented; exact g_of_ps (ps_isFeatureImplemented _))
      | (dc_head HaveEL; exact g_of_ps (ps_haveEL _))
      | (dc_head X_read; exact g_xRead64 _ ht)
      | (dc_head AArch64_MemZero; exact hMZ _)
      | (dc_head AArch64_SystemAccessTrap;
         first
         | (exact g_sysTrap24_el1 hTrap)
         | (exact g_sysTrap24_el2 hTrap hel2))

end IsaWitness.ModelIface.Step.S3Zva
