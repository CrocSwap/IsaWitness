/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore
import all ArmFull
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysDc
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysWalkAux
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysFrames.F06
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCalls
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkNoExplicit
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents

section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.System
open IsaWitness.Std.Exception IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ### `AArch64_IC__1` (`CacheOpScope_PoU`) maintTrace extraction and paired step -/

def icPrefix : SailM (CacheRecord × Bool) :=
  occLabel 2490 >>= fun l0 =>
  undefined_SecurityState l0 () >>= fun _ss =>
  occLabel 2491 >>= fun l1 =>
  undefined_CacheRecord l1 () >>= fun cache =>
  let cache : CacheRecord := { cache with
    acctype := AccessType.AccessType_IC, cachetype := CacheType.CacheType_Instruction,
    cacheop := CacheOp.CacheOp_Invalidate, opscope := CacheOpScope.CacheOpScope_PoU }
  dcVmid cache >>= fun cache =>
  dcAsid cache >>= fun cache =>
  ICInstNeedsTranslation CacheOpScope.CacheOpScope_PoU >>= fun need_translate =>
  pure (cache, need_translate)

theorem sync_icPrefix : SyncPair icPrefix := by
  unfold icPrefix
  refine sync_bind (sync_occLabel _) fun _ => ?_
  refine sync_bind (sync_undef_secState _) fun _ => ?_
  refine sync_bind (sync_occLabel _) fun _ => ?_
  refine sync_bind (sync_undef_cacheRecord _) fun _ => ?_
  refine sync_bind (sync_dcVmid _) fun _ => ?_
  refine sync_bind (sync_dcAsid _) fun _ => ?_
  exact sync_bind (sync_icNeedsTrans _) fun _ => sync_pure _

def icTail (regval : BitVec 64) (cache : CacheRecord) (needTrans : Bool) : SailM Unit :=
  let cache : CacheRecord := { cache with vaddress := regval }
  let cache : CacheRecord := { cache with shareability := Shareability.Shareability_NSH }
  let cache : CacheRecord := { cache with translated := needTrans }
  if (! needTrans) then do
    let w__17 ← __UNKNOWN_FullAddress ()
    let cache := { cache with paddress := w__17 }
    CACHE_OP cache
  else do
    let accdesc ← CreateAccDescIC cache
    let memaddrdesc ← AArch64_TranslateAddress regval accdesc true 0
    if (IsFault memaddrdesc) then
      AArch64_Abort regval memaddrdesc.fault
    else pure ()
    let cache : CacheRecord := { cache with cpas := CPASAtPAS memaddrdesc.paddress.paspace }
    let cache : CacheRecord := { cache with paddress := memaddrdesc.paddress }
    CACHE_OP cache

theorem sailME_run_bind_lift {α β : Type} (m : SailM α) (k : α → ArmFull.SailME β β) (s : State) :
    ArmFull.SailME.run (do let a ← (liftM m : ArmFull.SailME β α); k a) s =
      (m >>= fun a => ArmFull.SailME.run (k a)) s := by
  unfold ArmFull.SailME.run Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, EStateM.bind, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map]
  cases hm : m s <;> rfl

theorem sailME_run_lift {α : Type} (m : SailM α) (s : State) :
    ArmFull.SailME.run (liftM m : ArmFull.SailME α α) s = m s := by
  unfold ArmFull.SailME.run Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  simp only [Bind.bind, ExceptT.run, EStateM.bind, liftM, monadLift, MonadLift.monadLift,
    ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map]
  cases hm : m s <;> rfl

theorem sailME_run_throw_unit (m : SailM Unit) (s : State) :
    ArmFull.SailME.run (do let _ ← (liftM m : ArmFull.SailME Unit Unit); ArmFull.SailME.throw ()) s = m s := by
  unfold ArmFull.SailME.run Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run ArmFull.SailME.throw
    Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, EStateM.bind, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map]
  cases hm : m s with
  | error e u => rfl
  | ok a u => cases a; rfl

local macro "finish_ic_after_asid" : tactic =>
  `(tactic| (
    rw [sailME_run_bind_lift]
    refine bind_congr_sys fun needTrans _ => ?_
    cases needTrans
    · simp only [Bool.not_false, ↓reduceIte]
      rw [sailME_run_bind_lift]
      refine bind_congr_sys fun _ _ => sailME_run_throw_unit _ _
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [sailME_run_bind_lift]; refine bind_congr_sys fun _ _ => ?_
      rw [sailME_run_bind_lift]; refine bind_congr_sys fun md _ => ?_
      cases IsFault md
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact sailME_run_lift _ _
      · simp only [↓reduceIte]
        rw [sailME_run_bind_lift]
        refine bind_congr_sys fun _ _ => sailME_run_lift _ _))

local macro "finish_ic_eq" : tactic =>
  `(tactic| (
    rw [sailME_run_bind_lift]
    refine bind_congr_sys fun w15 _ => ?_
    by_cases hw : (w15.EL == EL0) = true
    · simp only [hw, ↓reduceIte, bind_assoc, pure_bind]
      rw [sailME_run_bind_lift]
      refine bind_congr_sys fun _ _ => by finish_ic_after_asid
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      finish_ic_after_asid))

theorem aarch64_ic_pou_eq_prefix_tail (regval : BitVec 64) (s : State) :
    AArch64_IC__1 regval CacheOpScope.CacheOpScope_PoU s =
      (icPrefix >>= fun (cache, needTrans) => icTail regval cache needTrans) s := by
  unfold AArch64_IC__1 icPrefix dcVmid dcAsid icTail
  have h1 : ((BEq.beq CacheOpScope.CacheOpScope_PoU CacheOpScope.CacheOpScope_ALLU) ||
      (BEq.beq CacheOpScope.CacheOpScope_PoU CacheOpScope.CacheOpScope_ALLUIS)) = false := rfl
  have h2 : (BEq.beq CacheOpScope.CacheOpScope_PoU CacheOpScope.CacheOpScope_PoU) = true := rfl
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ArmFull.assert, PreSail.assert,
    pure_bind, bind_assoc]
  rw [sailME_run_bind_lift]; refine bind_congr_sys fun _ _ => ?_
  rw [sailME_run_bind_lift]; refine bind_congr_sys fun _ _ => ?_
  rw [sailME_run_bind_lift]; refine bind_congr_sys fun _ _ => ?_
  rw [sailME_run_bind_lift]; refine bind_congr_sys fun _ _ => ?_
  rw [sailME_run_bind_lift]; simp only [pure_bind]
  rw [sailME_run_bind_lift]; refine bind_congr_sys fun b0 _ => ?_
  cases b0
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]; finish_ic_eq
  · simp only [↓reduceIte, bind_assoc]
    rw [sailME_run_bind_lift]
    refine bind_congr_sys fun bHost _ => ?_
    cases bHost
    · simp only [Bool.not_false, ↓reduceIte, pure_bind, bind_assoc]
      rw [sailME_run_bind_lift]
      refine bind_congr_sys fun p1 _ => ?_
      by_cases hp1 : (p1.EL == EL0) = true
      · simp only [hp1, ↓reduceIte, pure_bind, bind_assoc]
        rw [sailME_run_bind_lift]
        refine bind_congr_sys fun _ _ => by finish_ic_eq
      · simp only [hp1, Bool.false_eq_true, ↓reduceIte, bind_assoc]
        rw [sailME_run_bind_lift]
        refine bind_congr_sys fun p2 _ => ?_
        cases (p2.EL == EL1)
        · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]; finish_ic_eq
        · simp only [↓reduceIte, pure_bind, bind_assoc]
          rw [sailME_run_bind_lift]
          refine bind_congr_sys fun _ _ => by finish_ic_eq
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]; finish_ic_eq

theorem icTail_maintTrace {regval : BitVec 64} {cache : CacheRecord} {needTrans : Bool}
    {s t : State} (hrun : icTail regval cache needTrans s = .ok () t) :
    ∃ c : CacheRecord, maintTrace (eventDelta s t) = [.inl (cacheOperands c)] ∧ c.vaddress = regval := by
  unfold icTail at hrun
  cases needTrans with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Bind.bind, EStateM.bind] at hrun
    cases h1 : __UNKNOWN_FullAddress () s with
    | error e u => rw [h1] at hrun; cases hrun
    | ok fa u1 =>
      rw [h1] at hrun; dsimp only at hrun
      have he1 : u1.events = s.events := (sync_unknown_fullAddress.apply (lowEq_refl_local (fun _ => False) s) h1 h1).2.1
      rw [cacheOp_run] at hrun
      cases hrun
      let c := { { { { cache with vaddress := regval } with shareability := Shareability.Shareability_NSH }
        with translated := false } with paddress := fa }
      have ha : ({ u1 with events := u1.events.push (.cacheOp c) }).events.toList =
          s.events.toList ++ [.cacheOp c] := by simp [Array.toList_push, he1]
      refine ⟨c, ?_, rfl⟩
      rw [eventDelta_of_append ha]; rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind] at hrun
    cases h1 : CreateAccDescIC _ s with
    | error e u => rw [h1] at hrun; cases hrun
    | ok acc u1 =>
      rw [h1] at hrun; dsimp only at hrun
      have he1 : u1.events = s.events := ((sync_createAccDescIC _).apply (lowEq_refl_local (fun _ => False) s) h1 h1).2.1
      cases h2 : AArch64_TranslateAddress regval acc true 0 u1 with
      | error e u => rw [h2] at hrun; cases hrun
      | ok mad u2 =>
        rw [h2] at hrun; dsimp only at hrun
        have hmf := MaintenanceAuto.ArmFull.Functions.AArch64_TranslateAddress regval acc true 0
        have hdelMaint : maintTrace (eventDelta u1 u2) = [] := by
          have hm := hmf.delta u1; rw [h2] at hm; exact hm
        have haux := SysWalkAuxAuto.ArmFull.Functions.AArch64_TranslateAddress regval acc true 0
        unfold AuxMemDom at haux
        replace haux := haux u1
        rw [h2] at haux; dsimp only [resultState] at haux
        obtain ⟨_, _, ⟨delta, hdelEv⟩, _, _, _, _⟩ := haux
        rw [eventDelta_of_append hdelEv] at hdelMaint
        cases hf : IsFault mad with
        | true =>
          rw [hf] at hrun; simp only [↓reduceIte, EStateM.bind] at hrun
          cases hab : AArch64_Abort regval mad.fault u2 with
          | error e u => rw [hab] at hrun; cases hrun
          | ok _ u => exact absurd hab (abort_noOk regval mad.fault u2 () u)
        | false =>
          rw [hf] at hrun
          simp only [Bool.false_eq_true, ↓reduceIte] at hrun
          rw [cacheOp_run] at hrun
          cases hrun
          let c := { { { { { cache with vaddress := regval } with shareability := Shareability.Shareability_NSH }
            with translated := true } with cpas := CPASAtPAS mad.paddress.paspace } with paddress := mad.paddress }
          have ha : ({ u2 with events := u2.events.push (.cacheOp c) }).events.toList =
              s.events.toList ++ (delta ++ [.cacheOp c]) := by
            simp [Array.toList_push, hdelEv, he1, List.append_assoc]
          refine ⟨c, ?_, rfl⟩
          rw [eventDelta_of_append ha, maintTrace_append, hdelMaint]; rfl

theorem aarch64_ic_pou_pair {D : Nat → Prop} {s1 s2 t1 t2 : State}
    {regval1 regval2 : BitVec 64}
    (hctrl : SysCtrl s1 s2)
    (hlow : LowEq D s1 s2)
    (h1 : AArch64_IC__1 regval1 CacheOpScope.CacheOpScope_PoU s1 = .ok () t1)
    (h2 : AArch64_IC__1 regval2 CacheOpScope.CacheOpScope_PoU s2 = .ok () t2)
    (hpub : ∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa)
    (hmaint : maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2)) :
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  rw [aarch64_ic_pou_eq_prefix_tail regval1 s1] at h1
  rw [aarch64_ic_pou_eq_prefix_tail regval2 s2] at h2
  simp only [Bind.bind, EStateM.bind] at h1 h2
  cases hp1 : icPrefix s1 with
  | error e u => rw [hp1] at h1; cases h1
  | ok p1 u1 =>
    rw [hp1] at h1
    cases hp2 : icPrefix s2 with
    | error e u => rw [hp2] at h2; cases h2
    | ok p2 u2 =>
      rw [hp2] at h2
      obtain ⟨hpEq, he1, he2, hm1, hm2, hr1, hr2, hlow1⟩ := sync_icPrefix.apply hlow hp1 hp2
      subst hpEq
      rcases p1 with ⟨cache, needTrans⟩
      have hctrl1 : SysCtrl u1 u2 := hctrl.of_same_regs_mem hr1 hm1 hm2
      have hed1 : eventDelta s1 t1 = eventDelta u1 t1 := by simp [eventDelta, he1]
      have hed2 : eventDelta s2 t2 = eventDelta u2 t2 := by simp [eventDelta, he2]
      obtain ⟨c1, hmt1, hva1⟩ := icTail_maintTrace h1
      obtain ⟨c2, hmt2, hva2⟩ := icTail_maintTrace h2
      have hregEq : regval1 = regval2 := by
        rw [hed1, hed2, hmt1, hmt2] at hmaint
        injection hmaint with hhead
        injection hhead with hcEq
        have hvEq := congrArg (fun x => x.2.2.2.2.2.1) hcEq
        simpa [cacheOperands, hva1, hva2] using hvEq
      subst hregEq
      rw [hed1, hed2]
      rw [hed1] at hpub
      unfold icTail at h1 h2
      cases needTrans with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, Bind.bind, EStateM.bind] at h1 h2
        cases hf1 : __UNKNOWN_FullAddress () u1 with
        | error e u => rw [hf1] at h1; cases h1
        | ok fa1 w1 =>
          rw [hf1] at h1; dsimp only at h1
          cases hf2 : __UNKNOWN_FullAddress () u2 with
          | error e u => rw [hf2] at h2; cases h2
          | ok fa2 w2 =>
            rw [hf2] at h2; dsimp only at h2
            obtain ⟨hfa, hew1, hew2, _, _, _, _, hlow2⟩ := sync_unknown_fullAddress.apply hlow1 hf1 hf2
            subst hfa
            have hde1 : eventDelta u1 t1 = eventDelta w1 t1 := by simp [eventDelta, hew1]
            have hde2 : eventDelta u2 t2 = eventDelta w2 t2 := by simp [eventDelta, hew2]
            rw [hde1, hde2]
            exact cacheOp_lowEq hlow2 h1 h2
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind] at h1 h2
        cases ha1 : CreateAccDescIC _ u1 with
        | error e u => rw [ha1] at h1; cases h1
        | ok acc1 v1 =>
          rw [ha1] at h1; dsimp only at h1
          cases ha2 : CreateAccDescIC _ u2 with
          | error e u => rw [ha2] at h2; cases h2
          | ok acc2 v2 =>
            rw [ha2] at h2; dsimp only at h2
            obtain ⟨hacc, hev1, hev2, hmv1, hmv2, hrv1, hrv2, hlow2⟩ :=
              (sync_createAccDescIC _).apply hlow1 ha1 ha2
            subst hacc
            have hctrl2 : SysCtrl v1 v2 := hctrl1.of_same_regs_mem hrv1 hmv1 hmv2
            have hel0_acc : acc1.el = EL0 := createAccDescIC_el hctrl1.el0 ha1
            cases ht1 : AArch64_TranslateAddress regval1 acc1 true 0 v1 with
            | error e u => rw [ht1] at h1; cases h1
            | ok mad1 w1 =>
              rw [ht1] at h1; dsimp only at h1
              cases ht2 : AArch64_TranslateAddress regval1 acc1 true 0 v2 with
              | error e u => rw [ht2] at h2; cases h2
              | ok mad2 w2 =>
                rw [ht2] at h2; dsimp only at h2
                cases hflt1 : IsFault mad1 with
                | true =>
                  rw [hflt1] at h1; simp only [↓reduceIte, EStateM.bind] at h1
                  cases hab : AArch64_Abort regval1 mad1.fault w1 with
                  | error e u => rw [hab] at h1; cases h1
                  | ok _ u => exact absurd hab (abort_noOk regval1 mad1.fault w1 () u)
                | false =>
                  rw [hflt1] at h1
                  simp only [Bool.false_eq_true, ↓reduceIte] at h1
                  have haux1 := SysWalkAuxAuto.ArmFull.Functions.AArch64_TranslateAddress regval1 acc1 true 0
                  unfold AuxMemDom at haux1
                  have haux1_v1 := haux1 v1
                  rw [ht1] at haux1_v1; dsimp only [resultState] at haux1_v1
                  obtain ⟨_, _, ⟨dw1, hdw1⟩, _, _, _, _⟩ := haux1_v1
                  have hp1a : EventsPrefix v1 w1 := EventsPrefix.of_append hdw1
                  have hp1b : EventsPrefix w1 t1 := by
                    have ht1eq : t1 = { w1 with events := w1.events.push (.cacheOp { { { { { cache with vaddress := regval1 } with shareability := Shareability.Shareability_NSH } with translated := true } with cpas := CPASAtPAS mad1.paddress.paspace } with paddress := mad1.paddress }) } := by
                      have htmp := h1; rw [cacheOp_run] at htmp; cases htmp; rfl
                    rw [ht1eq]; exact EventsPrefix.of_append (Array.toList_push ..)
                  have hpub_walk : ∀ pa ∈ nonDataReadBytes (eventDelta v1 w1), ¬ D pa := by
                    intro pa hpa
                    apply hpub pa
                    have : eventDelta u1 t1 = eventDelta v1 t1 := by simp [eventDelta, hev1]
                    rw [this, hp1a.eventDelta_append hp1b, nonDataReadBytes_append]
                    exact List.mem_append_left _ hpa
                  obtain ⟨hmadEq, hwalkEv, hlow3⟩ :=
                    translateAddress_lowEq_sys D v1 v2 w1 w2 regval1 acc1 true 0 mad1 mad2
                      hctrl2.tlb hctrl2.rme hctrl2.reg hctrl2.mde hctrl2.hde hctrl2.gic
                      hel0_acc hlow2 ht1 ht2 hpub_walk
                  subst hmadEq
                  rw [hflt1] at h2
                  simp only [Bool.false_eq_true, ↓reduceIte] at h2
                  have haux2_v2 := haux1 v2
                  rw [ht2] at haux2_v2; dsimp only [resultState] at haux2_v2
                  obtain ⟨_, _, ⟨dw2, hdw2⟩, _, _, _, _⟩ := haux2_v2
                  have hp2a : EventsPrefix v2 w2 := EventsPrefix.of_append hdw2
                  have hcop2' : CACHE_OP _ w2 = .ok () t2 := h2
                  have hp2b : EventsPrefix w2 t2 := by
                    have ht2eq : t2 = { w2 with events := w2.events.push (.cacheOp { { { { { cache with vaddress := regval1 } with shareability := Shareability.Shareability_NSH } with translated := true } with cpas := CPASAtPAS mad1.paddress.paspace } with paddress := mad1.paddress }) } := by
                      have htmp := h2; rw [cacheOp_run] at htmp; cases htmp; rfl
                    rw [ht2eq]; exact EventsPrefix.of_append (Array.toList_push ..)
                  obtain ⟨hcopEv, hlow4⟩ := cacheOp_lowEq hlow3 h1 h2
                  have hde1 : eventDelta u1 t1 = eventDelta v1 w1 ++ eventDelta w1 t1 := by
                    have : eventDelta u1 t1 = eventDelta v1 t1 := by simp [eventDelta, hev1]
                    rw [this, hp1a.eventDelta_append hp1b]
                  have hde2 : eventDelta u2 t2 = eventDelta v2 w2 ++ eventDelta w2 t2 := by
                    have : eventDelta u2 t2 = eventDelta v2 t2 := by simp [eventDelta, hev2]
                    rw [this, hp2a.eventDelta_append hp2b]
                  rw [hde1, hde2]
                  refine ⟨by simp [List.map_append, hwalkEv, hcopEv], ?_⟩
                  refine ⟨hlow4.regs, fun pa hnot => hlow4.mem pa (fun h => hnot ?_), hlow4.rest⟩
                  rcases h with hd | hw
                  · exact .inl hd
                  · right; rw [contentWrittenBytes_append]; exact List.mem_append_right _ hw


end IsaWitness.Std.Leak
end
