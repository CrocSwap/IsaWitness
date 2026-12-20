/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.DcLeaves
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemSingleSet

@[expose] public noncomputable section
/-!
# D2731 / D2739: `Orig` proofs for `AArch64_DataMemZero` and `AArch64_MemZero` (`DC ZVA`)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

private theorem orig_haveMTE2_false_bind {A B : OPred} {β : Type} (k : Bool → M β)
    (hctrl : ∀ s m u, A s m u → OEL0 s m u)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig A B (k false)) :
    Orig A B ((HaveMTE2Ext () : M Bool) >>= k) := by
  have hmr1 : MemReify (HaveMTE2Ext () : M Bool) := by unfold HaveMTE2Ext IsFeatureImplemented; mr_auto
  refine ⟨mr_bind _ k hmr1 hmr, fun s m u hu hside => ?_⟩
  have hfe : featureAt u.regs .FEAT_MTE2 = false := by
    have ho := hctrl s m u hu
    rw [featureAt, ← ho.2.2.1.feat]; exact ho.1.noMTE2
  have hbind : ((HaveMTE2Ext () : M Bool) >>= k) u = k false u := by
    unfold HaveMTE2Ext IsFeatureImplemented
    change k (featureAt u.regs .FEAT_MTE2) u = k false u
    rw [hfe]
  rw [hbind] at hside ⊢
  exact hk.2 s m u hu hside

private theorem orig_haveTME_false_bind {A B : OPred} {β : Type} (k : Bool → M β)
    (hctrl : ∀ s m u, A s m u → OEL0 s m u)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig A B (k false)) :
    Orig A B ((HaveTME () : M Bool) >>= k) := by
  have hmr1 : MemReify (HaveTME () : M Bool) := by unfold HaveTME IsFeatureImplemented; mr_auto
  refine ⟨mr_bind _ k hmr1 hmr, fun s m u hu hside => ?_⟩
  have hfe : featureAt u.regs .FEAT_TME = false := by
    have ho := hctrl s m u hu
    rw [featureAt, ← ho.2.2.1.feat]; exact ho.1.noTME
  have hbind : ((HaveTME () : M Bool) >>= k) u = k false u := by
    unfold HaveTME IsFeatureImplemented
    change k (featureAt u.regs .FEAT_TME) u = k false u
    rw [hfe]
  rw [hbind] at hside ⊢
  exact hk.2 s m u hu hside

private theorem orig_haveMTE2_and_false_bind {A B : OPred} {β : Type} (c : Bool) (k : Bool → M β)
    (hctrl : ∀ s m u, A s m u → OEL0 s m u)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig A B (k false)) :
    Orig A B ((do pure ((← do HaveMTE2Ext ()) && c) : M Bool) >>= k) := by
  have h1 : ((do pure ((← do HaveMTE2Ext ()) && c) : M Bool) >>= k) =
      ((HaveMTE2Ext () : M Bool) >>= fun b => k (b && c)) := by
    funext u; simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
    cases (HaveMTE2Ext () : M Bool) u <;> rfl
  rw [h1]
  exact orig_haveMTE2_false_bind (fun b => k (b && c)) hctrl (fun b => hmr (b && c)) (by simpa using hk)

/-- Bind `AArch64_TranslateAddress` on `DCZero`, exposing same-page `IsEl0ReadByte ∧ OkWritePage`
on non-faulting returns. -/
theorem orig_translateAddress_dcZero_bind (hDC : SupplyDcTranslate) {B : OPred} {β : Type}
    (va : BitVec 64) (acc : AccessDescriptor) (size : Int)
    (hacc : accDcB acc = true) (hzero : acc.acctype = .AccessType_DCZero)
    (k : AddressDescriptor → M β)
    (hmrk : ∀ ad, MemReify (k ad))
    (hk : ∀ (s : State) (ad : AddressDescriptor),
      (IsFault ad = false →
        ad.paddress.address.toNat % 4096 = va.toNat % 4096 ∧
        ∀ i, va.toNat % 4096 + i < 4096 →
          IsEl0ReadByte s (ad.paddress.address.toNat + i) ∧
          OkWritePage s (ad.paddress.address.toNat + i)) →
      Orig (OEL0At s) B (k ad)) :
    Orig OEL0 B (AArch64_TranslateAddress va acc true size >>= k) := by
  obtain ⟨hel, hns, hkind, hplain⟩ := dcKind_of_b hacc
  have hmrp := (translateAddress_sideSync va acc true size).1
  refine ⟨mr_bind _ k hmrp hmrk, fun s m_ref u hu hside => ?_⟩
  obtain ⟨hctrl, hdis, hregs, hinv⟩ := hu
  obtain ⟨c, hc⟩ := hctrl.cfgAll va
  have hDc := dcScope_of_oel0 ⟨hctrl, hdis, hregs, hinv⟩ hc hel hns hkind hplain
  obtain ⟨dp, hep, hmp⟩ := hmrp u
  have hnp : newEvents u (AArch64_TranslateAddress va acc true size u) = dp := newEvents_of hep
  have hside1 : Side armCls u.mem m_ref (newEvents u (AArch64_TranslateAddress va acc true size u)) := by
    cases hp : AArch64_TranslateAddress va acc true size u with
    | error e t =>
      have hbind0 : (AArch64_TranslateAddress va acc true size >>= k) u = .error e t := by
        simp [Bind.bind, EStateM.bind, hp]
      rw [hbind0] at hside
      exact hside
    | ok ad t =>
      have hbind0 : (AArch64_TranslateAddress va acc true size >>= k) u = k ad t := by
        simp [Bind.bind, EStateM.bind, hp]
      rw [hbind0] at hside
      rw [hp] at hep hmp; dsimp only [finSt] at hep hmp
      obtain ⟨df, hef, _⟩ := hmrk ad t
      have htot : (finSt (k ad t)).events.toList = u.events.toList ++ (dp ++ df) := by
        rw [hef, hep, List.append_assoc]
      have hntot : newEvents u (k ad t) = dp ++ df := newEvents_of htot
      rw [hntot, side_append] at hside
      rw [← hp, hnp]; exact hside.1
  obtain ⟨ad, t_ref, o, up, hrun_ref, hsync, hnev_eq, hm_replay, hAg, hregs_ref, hm_upd, hEv, hcls_p, httw_p⟩ :=
    translateAddress_dc_side_origins hDC (s := s) hDc hplain.2.2.2.2.1 hside1
  let t : State := {t_ref with mem := (replayWrites
    (newEvents {u with mem := m_ref} (AArch64_TranslateAddress va acc true size {u with mem := m_ref})) u.mem)}
  have hpu : AArch64_TranslateAddress va acc true size u = .ok ad t := by
    rw [hsync]; rfl
  have hbind : (AArch64_TranslateAddress va acc true size >>= k) u = k ad t := by
    simp [Bind.bind, EStateM.bind, hpu]
  rw [hbind] at hside ⊢
  rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
  obtain ⟨df, hef, _⟩ := hmrk ad t
  have htot : (finSt (k ad t)).events.toList = u.events.toList ++ (dp ++ df) := by
    rw [hef, hep, List.append_assoc]
  have hntot : newEvents u (k ad t) = dp ++ df := newEvents_of htot
  have hnf : newEvents t (k ad t) = df := newEvents_of hef
  rw [hntot, side_append] at hside
  have hcfg_same : ∀ x, cfgAt {u with mem := m_ref} x = cfgAt s x :=
    hctrl.cfgSame {u with mem := m_ref} hregs
  have hregs' : OriginRegsEq s.regs t.regs := originRegsEq_of_regs hregs_ref hregs
  have hinv' : TakenMem s (replayWrites dp m_ref) := by
    rw [← hnp, ← hm_replay, hm_upd]
    cases up with
    | none => simpa [applyUpdate] using hinv
    | some lu =>
      obtain ⟨ac, alt, halt, hlu_eq⟩ := hEv.1 lu rfl
      rw [← hlu_eq]
      exact takenMem_applyUpdate hinv hc halt (fun x c' hc' => hctrl.cfgUniform x va c' c hc' hc)
  have hpage_facts : IsFault ad = false →
      ad.paddress.address.toNat % 4096 = va.toNat % 4096 ∧
      ∀ i, va.toNat % 4096 + i < 4096 →
        IsEl0ReadByte s (ad.paddress.address.toNat + i) ∧
        OkWritePage s (ad.paddress.address.toNat + i) := by
    intro hnfault
    have hag := hAg.2
    cases o with
    | fault k lv =>
      unfold IsFault at hnfault
      rw [hag.1] at hnfault
      cases k <;> exact absurd hnfault (by decide)
    | ok pa attrs nG gp =>
      obtain ⟨alt, halt, hout⟩ := hEv.2.1 hzero pa attrs nG gp rfl
      have hpa : ad.paddress.address.toNat = pa := hag.2.1
      rw [hpa]
      refine ⟨ok_pa_mod4096 halt hout, fun i hi => ?_⟩
      have hbounds := hctrl.cfgBounds va c hc
      have hcfg_same_sm : ∀ x, cfgAt {s with mem := m_ref} x = cfgAt s x :=
        hctrl.cfgSame {s with mem := m_ref} (originRegsEq_refl s.regs)
      have hcfg_sm : cfgAt {s with mem := m_ref} va = some c := by rw [hcfg_same_sm va]; exact hc
      have hfetch : (accessOf acc true).fetch = false := by
        unfold accessOf; rw [hzero]; rfl
      have hrw : (accessOf acc true).read = true ∨ (accessOf acc true).write = true := by
        unfold accessOf
        rcases hkind.2 with ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, hw⟩
        · rw [hzero] at he; cases he
        · rw [hzero] at he; cases he
        · exact Or.inr hw
      have hmem_eq : memOf {u with mem := m_ref} = memOf {s with mem := m_ref} := rfl
      have halt_sm : alt ∈ (translate c (memOf {s with mem := m_ref}) (accessOf acc true) va).alts := by
        rw [← hmem_eq]; exact halt
      have hcfg_sm_i : cfgAt {s with mem := m_ref} (BitVec.ofNat 64 (va.toNat + i)) = some c := by
        rw [hcfg_same_sm, hctrl.cfgPage va i hi]; exact hc
      have hdata_sm : IsEl0DataByte {s with mem := m_ref} (pa + i) :=
        isEl0DataByte_same_page (u := {s with mem := m_ref}) hcfg_sm_i hfetch hrw halt_sm hout hi hbounds.1 hbounds.2
      have hread_s : IsEl0ReadByte s (pa + i) :=
        isEl0ReadByte_before hinv hcfg_same_sm (isEl0ReadByte_of_data hdata_sm)
      refine ⟨hread_s, ?_⟩
      have hacc_w : (accessOf acc true).write = true := by
        unfold accessOf
        rcases hkind.2 with ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, hw⟩
        · rw [hzero] at he; cases he
        · rw [hzero] at he; cases he
        · exact hw
      have hokw_sm : OkWritePage {s with mem := m_ref} (pa + i) :=
        okWritePage_same_page (u := {s with mem := m_ref}) hcfg_sm hacc_w halt_sm hout hi
      exact okWritePage_before (s := s) (t := {s with mem := m_ref}) hinv hcfg_same_sm hokw_sm
  have hside_k : Side armCls t.mem (replayWrites dp m_ref) (newEvents t (k ad t)) := by
    rw [hnf, hmp]; exact hside.2
  have h2 := (hk s ad hpage_facts).2 s (replayWrites dp m_ref) t
    ⟨rfl, hctrl, hdis, hregs', hinv'⟩ hside_k
  have httw_s : TTWWritesInWalk s dp := by
    rw [← hnp]; exact ttwWritesInWalk_of_takenMem hinv hcfg_same httw_p
  have hcls_s : ClsTouchesEl0 s dp := by
    rw [← hnp]; exact hcls_p
  refine ⟨⟨?_, ?_⟩, ?_, fun _ => h2.2.2 (oel0_idle ⟨hctrl, hdis, hregs', hinv'⟩)⟩
  · rw [hntot]; exact clsTouchesEl0_append hcls_s (by rw [← hnf]; exact h2.1.1)
  · rw [hntot]; exact ttwWritesInWalk_append httw_s (by rw [← hnf]; exact h2.1.2)
  · intro b v hv
    rw [hntot, replayWrites_append, ← hnf]
    exact h2.2.1 b v hv

private theorem orig_bind_noret_at {A B : OPred} {α β : Type} (p : M α) (f : α → M β)
    (hp : Orig A OFF p) (hmrf : ∀ a, MemReify (f a)) : Orig A B (p >>= f) :=
  orig_bind OFF p f hp (fun a => ⟨hmrf a, fun _ _ _ h => False.elim h⟩)

structure DataMemZeroDeps : Prop where
  setDeps : MemSingleSetDeps
  origIsDebug : ∀ f, Orig OEL0 OEL0 (IsDebugException f)
  mrTagAccess : ∀ el, MemReify (AArch64_AllocationTagAccessIsEnabled el)
  mrTagFault : ∀ va acc, MemReify (AArch64_TagCheckFault va acc)
  mrMemTx : ∀ ma, MemReify (MemHasTransactionalAccess ma)

/-- `AArch64_DataMemZero` satisfies `Orig OEL0 OEL0` for in-page `DCZero` block zeroing. -/
theorem orig_dataMemZero (hDC : SupplyDcTranslate) (ddeps : DataMemZeroDeps)
    (regval vaddress : BitVec 64) (accdesc_in : AccessDescriptor) (size : Int)
    (hacc : accDcB accdesc_in = true) (hzero : accdesc_in.acctype = .AccessType_DCZero)
    (hsz0 : 0 ≤ size) (hpage : vaddress.toNat % 4096 + size.toNat ≤ 4096) :
    Orig OEL0 OEL0 (AArch64_DataMemZero regval vaddress accdesc_in size) := by
  let deps := ddeps.setDeps
  have hnonTTW : ∀ u, AccessDescriptor_to_Access_kind accdesc_in ≠ .AK_ttw u := by intro u; unfold AccessDescriptor_to_Access_kind; rw [hzero]; intro h; cases h
  have hmr_mte : MemReify (HaveMTE2Ext () : M Bool) := by unfold HaveMTE2Ext IsFeatureImplemented; mr_auto
  have hmr_tme : MemReify (HaveTME () : M Bool) := by unfold HaveTME IsFeatureImplemented; mr_auto
  have hmr_ta := ddeps.mrTagAccess
  have hmr_tc := deps.mrTagChecked
  have hmr_tr := fun va acc al sz => (translateAddress_sideSync va acc al sz).1
  have hmr_dbg := fun f => (ddeps.origIsDebug f).1
  have hmr_ab := fun va f => (deps.origAbort va f).1
  have hmr_ftx := deps.mrFailTx
  have hmr_mtx := ddeps.mrMemTx
  have hmr_ct := deps.mrCheckTag
  have hmr_imp := fun s => (deps.origImpdef s).1
  have hmr_tf := ddeps.mrTagFault
  have hmr_ew := fun st d sz acc => (deps.origExtWrite st d sz acc).1
  have hmr_pw : ∀ d sz acc v, MemReify (PhysMemWrite d sz acc none v) := fun d sz acc v => (SSDirect.ArmFull.Functions.PhysMemWrite d sz acc none v).1
  unfold AArch64_DataMemZero
  dsimp only
  refine orig_bind OEL0 _ _ (orig_bind OEL0 _ _ (orig_occ _ ors_EE) (fun l => deps.origUndefStatus l)) (fun memstatus => ?_)
  refine orig_haveMTE2_and_false_bind accdesc_in.tagaccess _ (fun _ _ _ h => h) (fun _ => by mr_auto) ?_
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  refine orig_haveMTE2_and_false_bind accdesc_in.tagchecked _ (fun _ _ _ h => h) (fun _ => by mr_auto) ?_
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  refine orig_translateAddress_dcZero_bind hDC vaddress accdesc_in size hacc hzero _ (fun _ => by mr_auto) (fun hs memaddrdesc hpf => ?_)
  by_cases hflt : IsFault memaddrdesc = true
  · rw [ite_eq_left hflt]
    refine orig_bind_noret_at _ _ ?_ (fun _ => by mr_auto)
    refine orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (ddeps.origIsDebug _)) (fun w6 =>
      orig_ite (w6 = true) _ _
        (fun _ => orig_weaken _ (deps.origAbort _ _) (fun _ _ _ h => oel0_idle h.2) (fun _ _ _ h => h))
        (fun _ => orig_weaken _ (deps.origAbort _ _) (fun _ _ _ h => oel0_idle h.2) (fun _ _ _ h => h)))
  · rw [ite_eq_right hflt]
    have hnf : IsFault memaddrdesc = false := Bool.eq_false_iff.mpr hflt
    obtain ⟨hpa_mod, hpa_bytes⟩ := hpf hnf
    have hbytes : ∀ a, memaddrdesc.paddress.address.toNat ≤ a →
        a < memaddrdesc.paddress.address.toNat + size.toNat → OkWritePage hs a ∧ IsEl0ReadByte hs a := by
      intro a hlo hhi
      have ⟨hr, hw⟩ := hpa_bytes (a - memaddrdesc.paddress.address.toNat) (by omega)
      have ha : memaddrdesc.paddress.address.toNat + (a - memaddrdesc.paddress.address.toNat) = a := by omega
      rw [ha] at hr hw
      exact ⟨hw, hr⟩
    refine orig_haveTME_false_bind _ (fun _ _ _ h => h.2) (fun _ => by mr_auto) ?_
    simp only [Bool.false_eq_true, ite_false]
    refine orig_bind (OEL0At hs) _ _ ?_ (fun _ => orig_pure () (fun _ _ _ _ h hr => ors_EE _ _ _ _ h.2 hr))
    refine orig_bind (OEL0At hs) _ _ ?_ (fun _ => orig_pure _ (ors_at hs))
    show Orig (OEL0At hs) (OEL0At hs) (IntRange.forIn' _ _ _)
    unfold IntRange.forIn'
    refine orig_intLoop_inv (ors_at hs)
      (fun i lv => 0 ≤ i ∧ i ≤ size ∧ (i < size → lv.1.paddress.address.toNat = memaddrdesc.paddress.address.toNat + i.toNat))
      _ _ ?_ (fun i hi lv hinv => ?_) _ _ _ ⟨by dsimp; omega, by dsimp; omega, fun _ => by simp⟩
    · intro _ _ _; mr_auto
    obtain ⟨hi0, hisz, hpa_cur⟩ := hinv
    have hi_lt : i.toNat < size.toNat := by
      simp only [Membership.mem] at hi
      have hhi := hi.1.2
      omega
    have hpa_cur1 : lv.1.paddress.address.toNat = memaddrdesc.paddress.address.toNat + i.toNat := hpa_cur (by omega)
    have hbyte_i : ∀ a, lv.1.paddress.address.toNat ≤ a → a < lv.1.paddress.address.toNat + 1 → OkWritePage hs a ∧ IsEl0ReadByte hs a := by
      intro a hlo hhi
      exact hbytes a (by omega) (by omega)
    refine ⟨?_, fun _ _ u hu _ r t hr => ?_⟩
    · refine orig_haveMTE2_and_false_bind accdesc_in.tagchecked _ (fun _ _ _ h => h.2) (fun _ => by mr_auto) ?_
      simp only [Bool.false_eq_true, ite_false]
      refine orig_bind (OEL0At hs) _ _ (orig_physMemWrite_at lv.1 1 accdesc_in none _ hs hnonTTW hbyte_i) (fun w14 => ?_)
      exact orig_ite _ _ _
        (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtWrite _ _ _ _)) (fun _ => orig_pure _ (ors_at hs)))
        (fun _ => orig_pure _ (ors_at hs))
    have hokb : ∀ {α β : Type} {p : M α} {f : α → M β} {u0 t0 : State} {r0 : β},
        (p >>= f) u0 = EStateM.Result.ok r0 t0 → ∃ a v, p u0 = EStateM.Result.ok a v ∧ f a v = EStateM.Result.ok r0 t0 := by
      intro α β p f u0 t0 r0 h
      simp only [Bind.bind, EStateM.bind] at h
      cases hp : p u0 with
      | error _ _ => rw [hp] at h; cases h
      | ok a v => rw [hp] at h; exact ⟨a, v, rfl, h⟩
    have hfe : featureAt u.regs .FEAT_MTE2 = false := by
      rw [featureAt, ← hu.2.2.2.1.feat]; exact hu.2.1.noMTE2
    obtain ⟨w11, s1, hw11, hr⟩ := hokb hr
    cases hw11
    have hf2 : (Register.FeatureImpl.get u.regs)[Sail.Int.toNatChecked (num_of_Feature Feature.FEAT_MTE2)]! = false := hfe
    simp only [hf2, Bool.false_and, Bool.false_eq_true, ite_false] at hr
    obtain ⟨w14, t1, hp1, hr⟩ := hokb hr
    have hres : r = ForInStep.yield ({ lv.1 with paddress := { lv.1.paddress with address := BitVec.addInt lv.1.paddress.address 1 } }, w14) := by
      by_cases hif : IsFault__2 w14 = true
      · rw [ite_eq_left hif] at hr; obtain ⟨_, t2, _, hr⟩ := hokb hr; cases hr; rfl
      · rw [ite_eq_right hif] at hr; cases hr; rfl
    subst hres
    dsimp only
    refine ⟨by omega, by omega, fun hi_next => ?_⟩
    have h56 : lv.1.paddress.address.toNat + 1 < 2 ^ 56 := by
      have hlt := memaddrdesc.paddress.address.isLt
      have hmod := hpa_mod
      omega
    have hadd56 : (BitVec.addInt lv.1.paddress.address 1).toNat = lv.1.paddress.address.toNat + 1 := by
      simp only [BitVec.addInt, BitVec.toNat_add, BitVec.toNat_ofInt]
      have h1 : ((1 : Int) % ↑(2 ^ 56 : Nat)).toNat = 1 := by decide
      rw [h1, Nat.mod_eq_of_lt h56]
    rw [hadd56, hpa_cur1]; omega

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
