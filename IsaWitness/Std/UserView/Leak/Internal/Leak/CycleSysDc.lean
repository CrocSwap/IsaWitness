/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore
import all ArmFull
import all IsaWitness.Std.Forms.System.Immediate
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

/-! ### `AArch64_DC` maintTrace extraction and paired step -/

def ValidEl0DcOp (cacheop : CacheOp) (opscope : CacheOpScope) : Prop :=
  (cacheop = CacheOp.CacheOp_Clean ∨ cacheop = CacheOp.CacheOp_CleanInvalidate) ∧
  (opscope = CacheOpScope.CacheOpScope_PoC ∨ opscope = CacheOpScope.CacheOpScope_PoU ∨
   opscope = CacheOpScope.CacheOpScope_PoP ∨ opscope = CacheOpScope.CacheOpScope_PoDP)

theorem validDc_not_setWay {co : CacheOp} {os : CacheOpScope} (h : ValidEl0DcOp co os) :
    (BEq.beq os CacheOpScope.CacheOpScope_SetWay) = false := by
  rcases h.2 with rfl | rfl | rfl | rfl <;> rfl

theorem validDc_not_inv {co : CacheOp} {os : CacheOpScope} (h : ValidEl0DcOp co os) :
    (BEq.beq co CacheOp.CacheOp_Invalidate) = false := by
  rcases h.1 with rfl | rfl <;> rfl

def dcVmid (cache : CacheRecord) : SailM CacheRecord :=
  EL2Enabled () >>= fun w0 =>
  (if w0 then IsInHost () >>= fun w12 => pure (!w12) else pure false) >>= fun w13 =>
  if w13 then
    (readReg Register.PSTATE >>= fun p =>
      if p.EL == EL0 then pure true else readReg Register.PSTATE >>= fun q => pure (q.EL == EL1)) >>= fun w16 =>
    if w16 then
      let cache := { cache with is_vmid_valid := true }
      VMID_read () >>= fun w17 => pure { cache with vmid := w17 }
    else pure { cache with is_vmid_valid := false }
  else pure { cache with is_vmid_valid := false }

def dcAsid (cache : CacheRecord) : SailM CacheRecord :=
  readReg Register.PSTATE >>= fun w18 =>
  if w18.EL == EL0 then
    let cache := { cache with is_asid_valid := true }
    ASID_read () >>= fun w19 => pure { cache with asid := w19 }
  else pure { cache with is_asid_valid := false }

def dcOpScope (os : CacheOpScope) : SailM CacheOpScope :=
  (if BEq.beq os CacheOpScope.CacheOpScope_PoDP then
    __IMPDEF_boolean "Memory system does not supports PoDP"
  else pure false) >>= fun w21 =>
  let os := if w21 then CacheOpScope.CacheOpScope_PoP else os
  (if BEq.beq os CacheOpScope.CacheOpScope_PoP then
    __IMPDEF_boolean "Memory system does not supports PoP"
  else pure false) >>= fun w23 =>
  pure (if w23 then CacheOpScope.CacheOpScope_PoC else os)

def dcPrefix (cachetype : CacheType) (cacheop : CacheOp) (opscope_in : CacheOpScope) :
    SailM (CacheRecord × CacheOpScope × Bool) :=
  occLabel 2487 >>= fun l0 =>
  undefined_SecurityState l0 () >>= fun _ss =>
  occLabel 2488 >>= fun l1 =>
  undefined_CacheRecord l1 () >>= fun cache =>
  let cache : CacheRecord := { cache with
    acctype := AccessType.AccessType_DC, cachetype := cachetype,
    cacheop := cacheop, opscope := opscope_in }
  dcVmid cache >>= fun cache =>
  dcAsid cache >>= fun cache =>
  dcOpScope opscope_in >>= fun opscope =>
  DCInstNeedsTranslation opscope >>= fun w27 =>
  pure (cache, opscope, w27)

theorem sync_dcVmid (cache : CacheRecord) : SyncPair (dcVmid cache) := by
  unfold dcVmid
  refine sync_bind sync_el2Enabled fun b0 => ?_
  refine sync_bind ?_ fun b1 => ?_
  · cases b0
    · exact sync_pure _
    · exact sync_bind sync_isInHost fun _ => sync_pure _
  cases b1
  · exact sync_pure _
  · refine sync_bind ?_ fun b2 => ?_
    · refine sync_bind_pstate_el (k := fun el => if el == EL0 then pure true else readReg Register.PSTATE >>= fun q => pure (q.EL == EL1)) fun el => ?_
      split
      · exact sync_pure _
      · exact sync_bind_pstate_el (k := fun el2 => pure (el2 == EL1)) fun _ => sync_pure _
    cases b2
    · exact sync_pure _
    · exact sync_bind sync_vmidRead fun _ => sync_pure _

theorem sync_dcAsid (cache : CacheRecord) : SyncPair (dcAsid cache) := by
  unfold dcAsid
  refine sync_bind_pstate_el (k := fun el => if el == EL0 then let cache := { cache with is_asid_valid := true }; ASID_read () >>= fun w19 => pure { cache with asid := w19 } else pure { cache with is_asid_valid := false }) fun el => ?_
  split
  · exact sync_bind sync_asidRead fun _ => sync_pure _
  · exact sync_pure _

theorem sync_dcOpScope (os : CacheOpScope) : SyncPair (dcOpScope os) := by
  unfold dcOpScope
  refine sync_bind ?_ fun b1 => ?_
  · split
    · exact sync_impdef_podp
    · exact sync_pure _
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine sync_bind ?_ (fun _ => sync_pure _)
    split
    · exact sync_impdef_pop
    · exact sync_pure _
  · simp only [↓reduceIte]
    refine sync_bind ?_ (fun _ => sync_pure _)
    split
    · exact sync_impdef_pop
    · exact sync_pure _

theorem sync_dcPrefix (ct : CacheType) (co : CacheOp) (os : CacheOpScope) :
    SyncPair (dcPrefix ct co os) := by
  unfold dcPrefix
  refine sync_bind (sync_occLabel _) fun _ => ?_
  refine sync_bind (sync_undef_secState _) fun _ => ?_
  refine sync_bind (sync_occLabel _) fun _ => ?_
  refine sync_bind (sync_undef_cacheRecord _) fun _ => ?_
  refine sync_bind (sync_dcVmid _) fun _ => ?_
  refine sync_bind (sync_dcAsid _) fun _ => ?_
  refine sync_bind (sync_dcOpScope _) fun _ => ?_
  exact sync_bind (sync_dcNeedsTrans _) fun _ => sync_pure _

def dcTail (regval : BitVec 64) (cache : CacheRecord) (opscope : CacheOpScope)
    (needTrans : Bool) : SailM Unit := do
  let cache ←
    if needTrans then
      let cache : CacheRecord := { cache with vaddress := regval }
      let accdesc ← CreateAccDescDC cache
      let memaddrdesc ← AArch64_TranslateAddress regval accdesc true 0
      if (IsFault memaddrdesc) then
        AArch64_Abort regval memaddrdesc.fault
      else pure ()
      let cache : CacheRecord := { cache with translated := true }
      let cache : CacheRecord := { cache with paddress := memaddrdesc.paddress }
      let cache : CacheRecord := { cache with cpas := CPASAtPAS memaddrdesc.paddress.paspace }
      let cache : CacheRecord :=
        if ((BEq.beq opscope CacheOpScope.CacheOpScope_PoC) ||
            ((BEq.beq opscope CacheOpScope.CacheOpScope_PoP) ||
             (BEq.beq opscope CacheOpScope.CacheOpScope_PoDP)))
        then { cache with shareability := memaddrdesc.memattrs.shareability }
        else { cache with shareability := Shareability.Shareability_NSH }
      pure cache
    else
      let cache : CacheRecord := { cache with vaddress := regval }
      let cache : CacheRecord := { cache with translated := false }
      let w__33 ← __UNKNOWN_Shareability ()
      let cache := { cache with shareability := w__33 }
      let w__34 ← __UNKNOWN_FullAddress ()
      let cache := { cache with paddress := w__34 }
      pure cache
  let w__43 ←
    if (cache.translated && (BEq.beq cache.cpas CachePASpace.CPAS_Secure)) then
      let w__42 ← HaveSecureState ()
      pure (! w__42)
    else pure false
  if w__43 then pure () else CACHE_OP cache

local macro "finish_dc_eq" hpoE:ident os:ident : tactic =>
  `(tactic| (
    refine bind_congr_sys fun _ _ => ?_
    refine bind_congr_sys fun _ _ => ?_
    refine bind_congr_sys fun b1 _ => ?_
    refine bind_congr_sys fun b2 _ => ?_
    refine bind_congr_sys fun needTrans _ => ?_
    cases needTrans
    · obtain ⟨hE, hPA⟩ := $hpoE b1 b2
      simp only [hE, hPA, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    · simp only [↓reduceIte, bind_assoc, pure_bind]
      refine bind_congr_sys fun _ _ => ?_
      refine bind_congr_sys fun md _ => ?_
      let os2 := if b2 = true then CacheOpScope.CacheOpScope_PoC else if b1 = true then CacheOpScope.CacheOpScope_PoP else $os
      cases IsFault md
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
        by_cases hsh : ((os2 == CacheOpScope.CacheOpScope_PoC) || ((os2 == CacheOpScope.CacheOpScope_PoP) || (os2 == CacheOpScope.CacheOpScope_PoDP))) = true <;>
          (dsimp only [os2] at hsh; simp only [hsh, ↓reduceIte]; cases hsec : (BEq.beq (CPASAtPAS md.paddress.paspace) CachePASpace.CPAS_Secure) <;> simp only [hsec, Bool.true_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind])
      · simp only [↓reduceIte, bind_assoc, pure_bind]
        refine bind_congr_sys fun _ _ => ?_
        by_cases hsh : ((os2 == CacheOpScope.CacheOpScope_PoC) || ((os2 == CacheOpScope.CacheOpScope_PoP) || (os2 == CacheOpScope.CacheOpScope_PoDP))) = true <;>
          (dsimp only [os2] at hsh; simp only [hsh, ↓reduceIte]; cases hsec : (BEq.beq (CPASAtPAS md.paddress.paspace) CachePASpace.CPAS_Secure) <;> simp only [hsec, Bool.true_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind])))

theorem aarch64_dc_eq_prefix_tail (regval : BitVec 64) (ct : CacheType)
    (co : CacheOp) (os : CacheOpScope) (hv : ValidEl0DcOp co os) (s : State) :
    AArch64_DC regval ct co os s =
      (dcPrefix ct co os >>= fun (cache, opscope, needTrans) =>
        dcTail regval cache opscope needTrans) s := by
  have hsw := validDc_not_setWay hv
  have hinv := validDc_not_inv hv
  have hpoE : ∀ b1 b2 : Bool,
      let os1 := if b1 then CacheOpScope.CacheOpScope_PoP else os
      let os2 := if b2 then CacheOpScope.CacheOpScope_PoC else os1
      (BEq.beq os2 CacheOpScope.CacheOpScope_PoE) = false ∧
      (BEq.beq os2 CacheOpScope.CacheOpScope_PoPA) = false := by
    intro b1 b2
    rcases hv.2 with rfl | rfl | rfl | rfl <;> cases b1 <;> cases b2 <;> decide
  unfold AArch64_DC dcPrefix dcVmid dcAsid dcOpScope dcTail
  simp only [hsw, hinv, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  refine bind_congr_sys fun _ _ => ?_
  refine bind_congr_sys fun _ _ => ?_
  refine bind_congr_sys fun _ _ => ?_
  refine bind_congr_sys fun _ _ => ?_
  refine bind_congr_sys fun b0 _ => ?_
  cases b0
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]; finish_dc_eq hpoE os
  · simp only [↓reduceIte, bind_assoc]
    refine bind_congr_sys fun bHost _ => ?_
    cases bHost
    · simp only [Bool.not_false, ↓reduceIte, pure_bind, bind_assoc]
      refine bind_congr_sys fun p1 _ => ?_
      by_cases hp1 : (p1.EL == EL0) = true
      · simp only [hp1, ↓reduceIte, pure_bind]
        refine bind_congr_sys fun _ _ => by finish_dc_eq hpoE os
      · simp only [hp1]
        refine bind_congr_sys fun w16 _ => ?_
        cases w16
        · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]; finish_dc_eq hpoE os
        · simp only [↓reduceIte]
          refine bind_congr_sys fun _ _ => by finish_dc_eq hpoE os
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]; finish_dc_eq hpoE os

theorem dcTail_maintTrace {regval : BitVec 64} {cache : CacheRecord} {os : CacheOpScope}
    {needTrans : Bool} {s t : State}
    (hel3 : featureAt s.regs .FEAT_AA64EL3 = true)
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hrun : dcTail regval cache os needTrans s = .ok () t) :
    ∃ c : CacheRecord, maintTrace (eventDelta s t) = [.inl (cacheOperands c)] ∧ c.vaddress = regval := by
  unfold dcTail at hrun
  cases needTrans with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, Bool.false_and] at hrun
    cases h1 : __UNKNOWN_Shareability () s with
    | error e u => rw [h1] at hrun; cases hrun
    | ok sh u1 =>
      rw [h1] at hrun; dsimp only at hrun
      have he1 : u1.events = s.events := (sync_unknown_shareability.apply (lowEq_refl_local (fun _ => False) s) h1 h1).2.1
      cases h2 : __UNKNOWN_FullAddress () u1 with
      | error e u => rw [h2] at hrun; cases hrun
      | ok fa u2 =>
        rw [h2] at hrun; dsimp only at hrun
        have he2 : u2.events = u1.events := (sync_unknown_fullAddress.apply (lowEq_refl_local (fun _ => False) u1) h2 h2).2.1
        rw [cacheOp_run] at hrun
        cases hrun
        let c := { { { { cache with vaddress := regval } with translated := false } with shareability := sh } with paddress := fa }
        have ha : ({ u2 with events := u2.events.push (.cacheOp c) }).events.toList =
            s.events.toList ++ [.cacheOp c] := by
          simp [Array.toList_push, he2, he1]
        refine ⟨c, ?_, rfl⟩
        rw [eventDelta_of_append ha]
        rfl
  | true =>
    simp only [↓reduceIte, Bind.bind, EStateM.bind] at hrun
    cases h1 : CreateAccDescDC { cache with vaddress := regval } s with
    | error e u => rw [h1] at hrun; cases hrun
    | ok acc u1 =>
      rw [h1] at hrun; dsimp only at hrun
      have hs1 := (sync_createAccDescDC _).apply (lowEq_refl_local (fun _ => False) s) h1 h1
      have he1 : u1.events = s.events := hs1.2.1
      have hr1 : u1.regs = s.regs := hs1.2.2.2.2.2.1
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
        have hfe2 : u2.regs.FeatureImpl = s.regs.FeatureImpl := by
          have hf := sysFrame_translateAddress_feat regval acc true 0 u1 mad u2 h2
          dsimp only at hf
          rw [hf, hr1]
        have hel3' : featureAt u2.regs .FEAT_AA64EL3 = true := by
          rw [featureAt_congr hfe2]; exact hel3
        have hrme' : featureAt u2.regs .FEAT_RME = false := by
          rw [featureAt_congr hfe2]; exact hrme
        cases hf : IsFault mad with
        | true =>
          rw [hf] at hrun
          simp only [↓reduceIte, EStateM.bind] at hrun
          cases hab : AArch64_Abort regval mad.fault u2 with
          | error e u => rw [hab] at hrun; cases hrun
          | ok _ u => exact absurd hab (abort_noOk regval mad.fault u2 () u)
        | false =>
          rw [hf] at hrun
          simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, Pure.pure, EStateM.pure] at hrun
          let c : CacheRecord :=
            if ((BEq.beq os CacheOpScope.CacheOpScope_PoC) ||
                ((BEq.beq os CacheOpScope.CacheOpScope_PoP) ||
                 (BEq.beq os CacheOpScope.CacheOpScope_PoDP))) = true then
              { { { { { cache with vaddress := regval } with translated := true } with paddress := mad.paddress }
                  with cpas := CPASAtPAS mad.paddress.paspace }
                with shareability := mad.memattrs.shareability }
            else
              { { { { { cache with vaddress := regval } with translated := true } with paddress := mad.paddress }
                  with cpas := CPASAtPAS mad.paddress.paspace }
                with shareability := Shareability.Shareability_NSH }
          have hrun' : CACHE_OP c u2 = .ok () t := by
            by_cases hsh : ((BEq.beq os CacheOpScope.CacheOpScope_PoC) ||
                ((BEq.beq os CacheOpScope.CacheOpScope_PoP) ||
                 (BEq.beq os CacheOpScope.CacheOpScope_PoDP))) = true <;>
            · simp only [c, hsh, ↓reduceIte] at hrun ⊢
              cases hsec : (BEq.beq (CPASAtPAS mad.paddress.paspace) CachePASpace.CPAS_Secure)
              · simpa only [hsec, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                  Pure.pure, EStateM.pure, Bind.bind, EStateM.bind] using hrun
              · simpa only [hsec, Bool.and_true, ↓reduceIte, Bind.bind, EStateM.bind,
                  haveSecureState_true hel3' hrme', Bool.not_true, Bool.false_eq_true,
                  Pure.pure, EStateM.pure] using hrun
          rw [cacheOp_run] at hrun'
          cases hrun'
          have ha : ({ u2 with events := u2.events.push (.cacheOp c) }).events.toList =
              s.events.toList ++ (delta ++ [.cacheOp c]) := by
            simp [Array.toList_push, hdelEv, he1, List.append_assoc]
          refine ⟨c, ?_, by dsimp only [c]; split <;> rfl⟩
          rw [eventDelta_of_append ha, maintTrace_append, hdelMaint]
          rfl

theorem aarch64_dc_pair {D : Nat → Prop} {s1 s2 t1 t2 : State}
    {regval1 regval2 : BitVec 64} {ct : CacheType} {co : CacheOp} {os : CacheOpScope}
    (hv : ValidEl0DcOp co os)
    (hctrl : SysCtrl s1 s2)
    (hlow : LowEq D s1 s2)
    (h1 : AArch64_DC regval1 ct co os s1 = .ok () t1)
    (h2 : AArch64_DC regval2 ct co os s2 = .ok () t2)
    (hpub : ∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa)
    (hmaint : maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2)) :
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  rw [aarch64_dc_eq_prefix_tail regval1 ct co os hv s1] at h1
  rw [aarch64_dc_eq_prefix_tail regval2 ct co os hv s2] at h2
  simp only [Bind.bind, EStateM.bind] at h1 h2
  cases hp1 : dcPrefix ct co os s1 with
  | error e u => rw [hp1] at h1; cases h1
  | ok p1 u1 =>
    rw [hp1] at h1
    cases hp2 : dcPrefix ct co os s2 with
    | error e u => rw [hp2] at h2; cases h2
    | ok p2 u2 =>
      rw [hp2] at h2
      obtain ⟨hpEq, he1, he2, hm1, hm2, hr1, hr2, hlow1⟩ := (sync_dcPrefix ct co os).apply hlow hp1 hp2
      subst hpEq
      rcases p1 with ⟨cache, opscope, needTrans⟩
      have hctrl1 : SysCtrl u1 u2 := hctrl.of_same_regs_mem hr1 hm1 hm2
      have hfe2 : u2.regs.FeatureImpl = u1.regs.FeatureImpl :=
        (by have hr := hlow1.regs; unfold UserContentRegsEq at hr; rw [hr]; rfl)
      have hel3_2 : featureAt u2.regs .FEAT_AA64EL3 = true := by
        rw [featureAt_congr hfe2]; exact hctrl1.el3
      have hrme_2 : featureAt u2.regs .FEAT_RME = false := by
        rw [featureAt_congr hfe2]; exact hctrl1.rme
      -- Deduce regval1 = regval2 from maintTrace equality!
      have hed1 : eventDelta s1 t1 = eventDelta u1 t1 := by simp [eventDelta, he1]
      have hed2 : eventDelta s2 t2 = eventDelta u2 t2 := by simp [eventDelta, he2]
      obtain ⟨c1, hmt1, hva1⟩ := dcTail_maintTrace hctrl1.el3 hctrl1.rme h1
      obtain ⟨c2, hmt2, hva2⟩ := dcTail_maintTrace hel3_2 hrme_2 h2
      have hregEq : regval1 = regval2 := by
        rw [hed1, hed2, hmt1, hmt2] at hmaint
        injection hmaint with hhead
        injection hhead with hcEq
        have hvEq := congrArg (fun x => x.2.2.2.2.2.1) hcEq
        simpa [cacheOperands, hva1, hva2] using hvEq
      subst hregEq
      rw [hed1, hed2]
      rw [hed1] at hpub
      -- Now pair dcTail with identical regval1!
      unfold dcTail at h1 h2
      cases needTrans with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
          Bool.false_and] at h1 h2
        cases hs1 : __UNKNOWN_Shareability () u1 with
        | error e u => rw [hs1] at h1; cases h1
        | ok sh1 v1 =>
          rw [hs1] at h1; dsimp only at h1
          cases hs2 : __UNKNOWN_Shareability () u2 with
          | error e u => rw [hs2] at h2; cases h2
          | ok sh2 v2 =>
            rw [hs2] at h2; dsimp only at h2
            obtain ⟨hsh, hev1, hev2, _, _, _, _, hlow2⟩ := sync_unknown_shareability.apply hlow1 hs1 hs2
            subst hsh
            cases hf1 : __UNKNOWN_FullAddress () v1 with
            | error e u => rw [hf1] at h1; cases h1
            | ok fa1 w1 =>
              rw [hf1] at h1; dsimp only at h1
              cases hf2 : __UNKNOWN_FullAddress () v2 with
              | error e u => rw [hf2] at h2; cases h2
              | ok fa2 w2 =>
                rw [hf2] at h2; dsimp only at h2
                obtain ⟨hfa, hew1, hew2, _, _, _, _, hlow3⟩ := sync_unknown_fullAddress.apply hlow2 hf1 hf2
                subst hfa
                have hde1 : eventDelta u1 t1 = eventDelta w1 t1 := by simp [eventDelta, hew1, hev1]
                have hde2 : eventDelta u2 t2 = eventDelta w2 t2 := by simp [eventDelta, hew2, hev2]
                rw [hde1, hde2]
                exact cacheOp_lowEq hlow3 h1 h2
      | true =>
        simp only [↓reduceIte, Bind.bind, EStateM.bind] at h1 h2
        cases ha1 : CreateAccDescDC { cache with vaddress := regval1 } u1 with
        | error e u => rw [ha1] at h1; cases h1
        | ok acc1 v1 =>
          rw [ha1] at h1; dsimp only at h1
          cases ha2 : CreateAccDescDC { cache with vaddress := regval1 } u2 with
          | error e u => rw [ha2] at h2; cases h2
          | ok acc2 v2 =>
            rw [ha2] at h2; dsimp only at h2
            obtain ⟨hacc, hev1, hev2, hmv1, hmv2, hrv1, hrv2, hlow2⟩ :=
              (sync_createAccDescDC _).apply hlow1 ha1 ha2
            subst hacc
            have hctrl2 : SysCtrl v1 v2 := hctrl1.of_same_regs_mem hrv1 hmv1 hmv2
            have hel0_acc : acc1.el = EL0 := createAccDescDC_el hctrl1.el0 ha1
            cases ht1 : AArch64_TranslateAddress regval1 acc1 true 0 v1 with
            | error e u => rw [ht1] at h1; cases h1
            | ok mad1 w1 =>
              rw [ht1] at h1; dsimp only at h1
              cases ht2 : AArch64_TranslateAddress regval1 acc1 true 0 v2 with
              | error e u => rw [ht2] at h2; cases h2
              | ok mad2 w2 =>
                rw [ht2] at h2; dsimp only at h2
                -- Extract nonDataReadBytes for the walk prefix
                have hfe_w1 : w1.regs.FeatureImpl = v1.regs.FeatureImpl :=
                  sysFrame_translateAddress_feat regval1 acc1 true 0 v1 mad1 w1 ht1
                have hel3_w1 : featureAt w1.regs .FEAT_AA64EL3 = true := by
                  rw [featureAt_congr hfe_w1]; exact hctrl2.el3
                have hrme_w1 : featureAt w1.regs .FEAT_RME = false := by
                  rw [featureAt_congr hfe_w1]; exact hctrl2.rme
                -- Check IsFault mad1 = false
                cases hflt1 : IsFault mad1 with
                | true =>
                  rw [hflt1] at h1; simp only [↓reduceIte, EStateM.bind] at h1
                  cases hab : AArch64_Abort regval1 mad1.fault w1 with
                  | error e u => rw [hab] at h1; cases h1
                  | ok _ u => exact absurd hab (abort_noOk regval1 mad1.fault w1 () u)
                | false =>
                  rw [hflt1] at h1
                  simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, Pure.pure, EStateM.pure] at h1
                  let c1 : CacheRecord :=
                    if ((BEq.beq opscope CacheOpScope.CacheOpScope_PoC) ||
                        ((BEq.beq opscope CacheOpScope.CacheOpScope_PoP) ||
                         (BEq.beq opscope CacheOpScope.CacheOpScope_PoDP))) = true then
                      { { { { { cache with vaddress := regval1 } with translated := true } with paddress := mad1.paddress }
                          with cpas := CPASAtPAS mad1.paddress.paspace }
                        with shareability := mad1.memattrs.shareability }
                    else
                      { { { { { cache with vaddress := regval1 } with translated := true } with paddress := mad1.paddress }
                          with cpas := CPASAtPAS mad1.paddress.paspace }
                        with shareability := Shareability.Shareability_NSH }
                  have hcop1 : CACHE_OP c1 w1 = .ok () t1 := by
                    by_cases hsh : ((BEq.beq opscope CacheOpScope.CacheOpScope_PoC) ||
                        ((BEq.beq opscope CacheOpScope.CacheOpScope_PoP) ||
                         (BEq.beq opscope CacheOpScope.CacheOpScope_PoDP))) = true <;>
                    · simp only [c1, hsh, ↓reduceIte] at h1 ⊢
                      cases hsec : (BEq.beq (CPASAtPAS mad1.paddress.paspace) CachePASpace.CPAS_Secure)
                      · simpa only [hsec, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                          Pure.pure, EStateM.pure, Bind.bind, EStateM.bind] using h1
                      · simpa only [hsec, Bool.and_true, ↓reduceIte, Bind.bind, EStateM.bind,
                          haveSecureState_true hel3_w1 hrme_w1, Bool.not_true, Bool.false_eq_true,
                          Pure.pure, EStateM.pure] using h1
                  have haux1 := SysWalkAuxAuto.ArmFull.Functions.AArch64_TranslateAddress regval1 acc1 true 0
                  unfold AuxMemDom at haux1
                  have haux1_v1 := haux1 v1
                  rw [ht1] at haux1_v1; dsimp only [resultState] at haux1_v1
                  obtain ⟨_, _, ⟨dw1, hdw1⟩, _, _, _, _⟩ := haux1_v1
                  have hp1a : EventsPrefix v1 w1 := EventsPrefix.of_append hdw1
                  have hp1b : EventsPrefix w1 t1 := by
                    have ht1eq : t1 = { w1 with events := w1.events.push (.cacheOp c1) } := by
                      have htmp := hcop1; rw [cacheOp_run] at htmp; cases htmp; rfl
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
                  simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, Pure.pure, EStateM.pure] at h2
                  have hfe_w2 : w2.regs.FeatureImpl = w1.regs.FeatureImpl :=
                    (by have hr := hlow3.regs; unfold UserContentRegsEq at hr; rw [hr]; rfl)
                  have hel3_w2 : featureAt w2.regs .FEAT_AA64EL3 = true := by
                    rw [featureAt_congr hfe_w2]; exact hel3_w1
                  have hrme_w2 : featureAt w2.regs .FEAT_RME = false := by
                    rw [featureAt_congr hfe_w2]; exact hrme_w1
                  have hcop2 : CACHE_OP c1 w2 = .ok () t2 := by
                    by_cases hsh : ((BEq.beq opscope CacheOpScope.CacheOpScope_PoC) ||
                        ((BEq.beq opscope CacheOpScope.CacheOpScope_PoP) ||
                         (BEq.beq opscope CacheOpScope.CacheOpScope_PoDP))) = true <;>
                    · simp only [c1, hsh, ↓reduceIte] at h2 ⊢
                      cases hsec : (BEq.beq (CPASAtPAS mad1.paddress.paspace) CachePASpace.CPAS_Secure)
                      · simpa only [hsec, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                          Pure.pure, EStateM.pure, Bind.bind, EStateM.bind] using h2
                      · simpa only [hsec, Bool.and_true, ↓reduceIte, Bind.bind, EStateM.bind,
                          haveSecureState_true hel3_w2 hrme_w2, Bool.not_true, Bool.false_eq_true,
                          Pure.pure, EStateM.pure] using h2
                  have haux2_v2 := haux1 v2
                  rw [ht2] at haux2_v2; dsimp only [resultState] at haux2_v2
                  obtain ⟨_, _, ⟨dw2, hdw2⟩, _, _, _, _⟩ := haux2_v2
                  have hp2a : EventsPrefix v2 w2 := EventsPrefix.of_append hdw2
                  have hcop1' : CACHE_OP c1 w1 = .ok () t1 := hcop1
                  have hp2b : EventsPrefix w2 t2 := by
                    have ht2eq : t2 = { w2 with events := w2.events.push (.cacheOp c1) } := by
                      have htmp := hcop2; rw [cacheOp_run] at htmp; cases htmp; rfl
                    rw [ht2eq]; exact EventsPrefix.of_append (Array.toList_push ..)
                  obtain ⟨hcopEv, hlow4⟩ := cacheOp_lowEq hlow3 hcop1' hcop2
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
