/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.SveNfLeaves
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenRules

@[expose] public noncomputable section
/-!
# D2731 / D2739: `Orig` proofs for `MemSingleNF_read` (SVE `LDNF1`/`LDFF1`) and `AArch64_MemSingle_read__1` (including `IFETCH` & `SVE FF`)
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

/-- `AArch64_TranslateAddress` bind for `accInScopeNFB` (covers `GPR`, `IFETCH`, `ASIMD`, `SVE`,
including `.nonfault`/`.firstfault`). On non-faulting returns, exposes `IsEl0ReadByte` for data
accesses (and `OkWritePage` for writes). -/
theorem orig_translateAddress_nf_bind (hNF : SupplySveNfTranslate) {B : OPred} {β : Type}
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    (hacc : accInScopeNFB acc = true)
    (k : AddressDescriptor → M β)
    (hmrk : ∀ ad, MemReify (k ad))
    (hk : ∀ (s : State) (ad : AddressDescriptor),
      (IsFault ad = false →
        ad.paddress.address.toNat % 4096 = va.toNat % 4096 ∧
        (acc.acctype ≠ .AccessType_IFETCH → (acc.read = true ∨ acc.write = true) →
          ∀ i, va.toNat % 4096 + i < 4096 →
            IsEl0ReadByte s (ad.paddress.address.toNat + i) ∧
            (acc.write = true → OkWritePage s (ad.paddress.address.toNat + i)))) →
      Orig (OEL0At s) B (k ad)) :
    Orig OEL0 B (AArch64_TranslateAddress va acc aligned size >>= k) := by
  obtain ⟨hel, hns, hkind, hplain⟩ := accInScopeNF_of_b hacc
  have hmrp := (translateAddress_sideSync va acc aligned size).1
  refine ⟨mr_bind _ k hmrp hmrk, fun s m_ref u hu hside => ?_⟩
  obtain ⟨hctrl, hdis, hregs, hinv⟩ := hu
  obtain ⟨c, hc⟩ := hctrl.cfgAll va
  have I := inScopeV2NF_of_oel0 ⟨hctrl, hdis, hregs, hinv⟩ hc hel hns hkind hplain
  obtain ⟨dp, hep, hmp⟩ := hmrp u
  have hnp : newEvents u (AArch64_TranslateAddress va acc aligned size u) = dp := newEvents_of hep
  have hside1 : Side armCls u.mem m_ref (newEvents u (AArch64_TranslateAddress va acc aligned size u)) := by
    cases hp : AArch64_TranslateAddress va acc aligned size u with
    | error e t =>
      have hbind0 : (AArch64_TranslateAddress va acc aligned size >>= k) u = .error e t := by
        simp [Bind.bind, EStateM.bind, hp]
      rw [hbind0] at hside; exact hside
    | ok ad t =>
      have hbind0 : (AArch64_TranslateAddress va acc aligned size >>= k) u = k ad t := by
        simp [Bind.bind, EStateM.bind, hp]
      rw [hbind0] at hside
      rw [hp] at hep hmp; dsimp only [finSt] at hep hmp
      obtain ⟨df, hef, _⟩ := hmrk ad t
      have htot : (finSt (k ad t)).events.toList = u.events.toList ++ (dp ++ df) := by
        rw [hef, hep, List.append_assoc]
      have hntot : newEvents u (k ad t) = dp ++ df := newEvents_of htot
      rw [hntot, side_append] at hside
      rw [← hp, hnp]; exact hside.1
  obtain ⟨ad, t_ref, hrun_ref, hsync, hnev_eq, hm_replay, hcls_p, httw_p, hres⟩ :=
    translateAddress_nf_side_origins hNF (s := s) I hside1
  let t : State := {t_ref with mem := (replayWrites
    (newEvents {u with mem := m_ref} (AArch64_TranslateAddress va acc aligned size {u with mem := m_ref})) u.mem)}
  have hpu : AArch64_TranslateAddress va acc aligned size u = .ok ad t := by rw [hsync]; rfl
  have hbind : (AArch64_TranslateAddress va acc aligned size >>= k) u = k ad t := by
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
  have hregs_inv : OriginRegsEq s.regs t.regs ∧ TakenMem s (replayWrites dp m_ref) := by
    rcases hres with ⟨_, hr, hm⟩ | ⟨alt, halt, _, hra, hm_upd⟩
    · refine ⟨originRegsEq_of_regs hr hregs, ?_⟩
      rw [← hnp, ← hm_replay, hm]; exact hinv
    · refine ⟨originRegsEq_of_regsAfter hregs hra, ?_⟩
      rw [← hnp, ← hm_replay, hm_upd]
      exact takenMem_applyUpdate hinv hc halt (fun x c' hc' => hctrl.cfgUniform x va c' c hc' hc)
  have hpage_facts : IsFault ad = false →
      ad.paddress.address.toNat % 4096 = va.toNat % 4096 ∧
      (acc.acctype ≠ .AccessType_IFETCH → (acc.read = true ∨ acc.write = true) →
        ∀ i, va.toNat % 4096 + i < 4096 →
          IsEl0ReadByte s (ad.paddress.address.toNat + i) ∧
          (acc.write = true → OkWritePage s (ad.paddress.address.toNat + i))) := by
    intro hnfault
    rcases hres with ⟨hflt, _, _⟩ | ⟨alt, halt, hAg, _, _⟩
    · rw [hflt] at hnfault; cases hnfault
    · have hag := hAg.2
      cases hout : alt.outcome with
      | fault k lv =>
        rw [hout] at hag; unfold IsFault at hnfault; rw [hag.1] at hnfault
        cases k <;> exact absurd hnfault (by decide)
      | ok pa attrs nG gp =>
        rw [hout] at hag
        have hpa : ad.paddress.address.toNat = pa := hag.2.1
        rw [hpa]
        refine ⟨ok_pa_mod4096 halt hout, fun hdata hrw_acc i hi => ?_⟩
        have hbounds := hctrl.cfgBounds va c hc
        have hcfg_same_sm : ∀ x, cfgAt {s with mem := m_ref} x = cfgAt s x :=
          hctrl.cfgSame {s with mem := m_ref} (originRegsEq_refl s.regs)
        have hcfg_sm : cfgAt {s with mem := m_ref} va = some c := by rw [hcfg_same_sm va]; exact hc
        have hfetch : (accessOf acc aligned).fetch = false := by
          unfold accessOf; dsimp only; cases ht : acc.acctype <;> first | exact absurd ht hdata | decide
        have hrw : (accessOf acc aligned).read = true ∨ (accessOf acc aligned).write = true := by
          unfold accessOf; rcases hrw_acc with h | h <;> simp [h]
        have hmem_eq : memOf {u with mem := m_ref} = memOf {s with mem := m_ref} := rfl
        have halt_sm : alt ∈ (translate c (memOf {s with mem := m_ref}) (accessOf acc aligned) va).alts := by
          rw [← hmem_eq]; exact halt
        have hcfg_sm_i : cfgAt {s with mem := m_ref} (BitVec.ofNat 64 (va.toNat + i)) = some c := by
          rw [hcfg_same_sm, hctrl.cfgPage va i hi]; exact hc
        have hdata_sm : IsEl0DataByte {s with mem := m_ref} (pa + i) :=
          isEl0DataByte_same_page (u := {s with mem := m_ref}) hcfg_sm_i hfetch hrw halt_sm hout hi hbounds.1 hbounds.2
        have hread_s : IsEl0ReadByte s (pa + i) :=
          isEl0ReadByte_before hinv hcfg_same_sm (isEl0ReadByte_of_data hdata_sm)
        refine ⟨hread_s, fun hw => ?_⟩
        have hacc_w : (accessOf acc aligned).write = true := by unfold accessOf; exact hw
        have hokw_sm : OkWritePage {s with mem := m_ref} (pa + i) :=
          okWritePage_same_page (u := {s with mem := m_ref}) hcfg_sm hacc_w halt_sm hout hi
        exact okWritePage_before (s := s) (t := {s with mem := m_ref}) hinv hcfg_same_sm hokw_sm
  have hside_k : Side armCls t.mem (replayWrites dp m_ref) (newEvents t (k ad t)) := by
    rw [hnf, hmp]; exact hside.2
  have h2 := (hk s ad hpage_facts).2 s (replayWrites dp m_ref) t
    ⟨rfl, hctrl, hdis, hregs_inv.1, hregs_inv.2⟩ hside_k
  have httw_s : TTWWritesInWalk s dp := by
    rw [← hnp]; exact ttwWritesInWalk_of_takenMem hinv hcfg_same httw_p
  have hcls_s : ClsTouchesEl0 s dp := by
    rw [← hnp]; exact hcls_p
  refine ⟨⟨?_, ?_⟩, ?_, fun _ => h2.2.2 (oel0_idle ⟨hctrl, hdis, hregs_inv.1, hregs_inv.2⟩)⟩
  · rw [hntot]; exact clsTouchesEl0_append hcls_s (by rw [← hnf]; exact h2.1.1)
  · rw [hntot]; exact ttwWritesInWalk_append httw_s (by rw [← hnf]; exact h2.1.2)
  · intro b v hv
    rw [hntot, replayWrites_append, ← hnf]
    exact h2.2.1 b v hv

structure MemSingleNFDeps : Prop where
  origUndefBV : ∀ l n, Orig OEL0 OEL0 (undefined_bitvector_at l n)
  origUndefStatus : ∀ l, Orig OEL0 OEL0 (undefined_PhysMemRetStatus l ())
  origNoFault : ∀ acc, Orig OEL0 OEL0 (NoFault__1 acc)
  origCU : ∀ u, Orig OEL0 OEL0 (ConstrainUnpredictableBool u)
  origUnkBits : ∀ n, Orig OEL0 OEL0 (__UNKNOWN_bits n)
  origIsExtSync : ∀ st w d sz acc, Orig OEL0 OEL0 (IsExternalAbortTakenSynchronously st w d sz acc)
  mrTagChecked : ∀ va acc, MemReify (AArch64_AccessIsTagChecked va acc)
  mrCheckTag : ∀ d acc pt, MemReify (AArch64_CheckTag d acc pt)

private theorem orig_haveMTE2_and_false_nf {A B : OPred} {β : Type} (c : Bool) (k : Bool → M β)
    (hctrl : ∀ s m u, A s m u → OEL0 s m u)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig A B (k false)) :
    Orig A B ((do pure ((← do HaveMTE2Ext ()) && c) : M Bool) >>= k) := by
  have hmr1 : MemReify (HaveMTE2Ext () : M Bool) := by unfold HaveMTE2Ext IsFeatureImplemented; mr_auto
  have h1 : ((do pure ((← do HaveMTE2Ext ()) && c) : M Bool) >>= k) =
      ((HaveMTE2Ext () : M Bool) >>= fun b => k (b && c)) := by
    funext u; simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
    cases (HaveMTE2Ext () : M Bool) u <;> rfl
  rw [h1]
  refine ⟨mr_bind _ (fun b => k (b && c)) hmr1 (fun b => hmr (b && c)), fun s m u hu hside => ?_⟩
  have hfe : featureAt u.regs .FEAT_MTE2 = false := by
    have ho := hctrl s m u hu
    rw [featureAt, ← ho.2.2.1.feat]; exact ho.1.noMTE2
  have hbind : ((HaveMTE2Ext () : M Bool) >>= fun b => k (b && c)) u = k false u := by
    unfold HaveMTE2Ext IsFeatureImplemented
    change k (featureAt u.regs .FEAT_MTE2 && c) u = k false u
    rw [hfe]; rfl
  rw [hbind] at hside ⊢
  exact hk.2 s m u hu hside

/-- `MemSingleNF_read` satisfies `Orig OEL0 OEL0` for in-page SVE nonfault/firstfault reads. -/
theorem orig_memSingleNF_read (hNF : SupplySveNfTranslate) (deps : MemSingleNFDeps)
    (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor) (aligned : Bool)
    (hacc : accInScopeNFB accdesc_in = true)
    (hrw : accdesc_in.read = true ∨ accdesc_in.write = true)
    (hpage : address.toNat % 4096 + size ≤ 4096) :
    Orig OEL0 OEL0 (MemSingleNF_read address size accdesc_in aligned) := by
  have hmr_mte : MemReify (HaveMTE2Ext () : M Bool) := by unfold HaveMTE2Ext IsFeatureImplemented; mr_auto
  have hmr_tc := deps.mrTagChecked
  have hmr_tr := fun va acc al sz => (translateAddress_sideSync va acc al sz).1
  have hmr_unk := fun n => (deps.origUnkBits n).1
  have hmr_ct := deps.mrCheckTag
  have hmr_pr := fun d sz acc => (SSDirect.ArmFull.Functions.PhysMemRead d sz acc none).1
  have hmr_es := fun st w d sz acc => (deps.origIsExtSync st w d sz acc).1
  unfold MemSingleNF_read
  refine runSME origClosedE _ ?_
  refine orig_assert_bindE _ _ _ (fun hsve => ?_)
  have hdata : accdesc_in.acctype ≠ .AccessType_IFETCH := by
    intro h; rw [h] at hsve; cases hsve
  refine orig_assert_bindE _ _ _ (fun _ => ?_)
  refine bindE origClosedE _ _ (liftE origClosedE _ (mapG origClosedE _ _ (orig_bind OEL0 _ _ (orig_occ _ ors_EE) (fun l => deps.origUndefBV l _)))) (fun _ => ?_)
  refine bindE origClosedE _ _ (liftE origClosedE _ (orig_bind OEL0 _ _ (orig_occ _ ors_EE) (fun l => deps.origUndefStatus l))) (fun _ => ?_)
  refine bindE origClosedE _ _ (liftE origClosedE _ (deps.origNoFault _)) (fun _ => ?_)
  refine bindE origClosedE _ _ (liftE origClosedE _ (deps.origCU _)) (fun w0 => ?_)
  refine iteE origClosedE _ _ _
    (bindE origClosedE _ _ (liftE origClosedE _ (mapG origClosedE _ _ (deps.origUnkBits _))) (fun _ => pureE origClosedE _))
    ?_
  -- MemReify closure over ExceptT
  have mrE_bind : ∀ {ε α β : Type} (p : ExceptT ε M α) (f : α → ExceptT ε M β),
      MemReify p.run → (∀ a, MemReify (f a).run) → MemReify (p >>= f).run := by
    intro ε α β p f hp hf
    show MemReify (p.run >>= ExceptT.bindCont f)
    exact mr_bind _ _ hp (fun x => by cases x with | error e => exact mr_pure _ | ok a => exact hf a)
  have mrE_lift : ∀ {ε α : Type} (p : M α), MemReify p → MemReify (monadLift p : ExceptT ε M α).run := by
    intro ε α p hp
    show MemReify (Except.ok <$> p)
    exact mr_bind _ _ hp (fun _ => mr_pure _)
  have mrE_pure : ∀ {ε α : Type} (a : α), MemReify (pure a : ExceptT ε M α).run := fun _ => mr_pure _
  have mrE_throw : ∀ {ε α : Type} (e : ε), MemReify (ExceptT.run (SailME.throw e : SailME ε α)) := fun e => (throwSME origClosedE e).1
  have mrE_ite : ∀ {ε α : Type} (c : Bool) (p q : ExceptT ε M α),
      MemReify p.run → MemReify q.run → MemReify (if (c : Bool) then p else q).run := by
    intro ε α c p q hp hq; cases c <;> assumption
  have mrE_map : ∀ {ε α β : Type} (f : α → β) (p : M α), MemReify p → MemReify (f <$> (monadLift p : ExceptT ε M α)).run := by
    intro ε α β f p hp
    exact mr_bind _ _ (mrE_lift _ hp) (fun x => by cases x <;> exact mr_pure _)
  -- HaveMTE2Ext () && accdesc.tagchecked
  have hmte_bind : ∀ {ε β : Type} (c : Bool) (k : Bool → ExceptT ε M β),
      (∀ b, MemReify (k b).run) → Orig OEL0 OEL0 (k false).run →
      Orig OEL0 OEL0 (((monadLift (do pure ((← do HaveMTE2Ext ()) && c) : M Bool)) : ExceptT ε M Bool) >>= k).run := by
    intro ε β c k hmrk hk
    have heq : (((monadLift (do pure ((← do HaveMTE2Ext ()) && c) : M Bool)) : ExceptT ε M Bool) >>= k).run =
        ((do pure ((← do HaveMTE2Ext ()) && c) : M Bool) >>= fun b => (k b).run) := by
      funext u; simp only [ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.bindCont, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind]
      cases ((do pure ((← do HaveMTE2Ext ()) && c) : M Bool) u) <;> rfl
    rw [heq]
    exact orig_haveMTE2_and_false_nf c (fun b => (k b).run) (fun _ _ _ h => h) hmrk hk
  refine hmte_bind accdesc_in.tagchecked _ (fun w3 => ?_) ?_
  · refine mrE_bind _ _ (mrE_ite _ _ _ (mrE_bind _ _ (mrE_lift _ (hmr_tc _ _)) (fun _ => mrE_pure _)) (mrE_pure _)) (fun accdesc => ?_)
    refine mrE_bind _ _ (mrE_lift _ (hmr_tr _ _ _ _)) (fun ad => ?_)
    refine mrE_ite _ _ _ (mrE_bind _ _ (mrE_map _ _ (hmr_unk _)) (fun _ => mrE_pure _)) ?_
    refine mrE_ite _ _ _ (mrE_bind _ _ (mrE_map _ _ (hmr_unk _)) (fun _ => mrE_pure _)) ?_
    refine mrE_bind _ _ (mrE_lift _ (mr_bind _ _ hmr_mte (fun _ => mr_pure _))) (fun w8 => ?_)
    refine mrE_ite _ _ _ (mrE_bind _ _ (mrE_bind _ _ (mrE_lift _ (hmr_ct _ _ _)) (fun w9 =>
      mrE_ite _ _ _ (mrE_bind _ _ (mrE_map _ _ (hmr_unk _)) (fun _ => mrE_throw _)) (mrE_pure _))) (fun _ => ?_)) ?_
    all_goals
      refine mrE_bind _ _ (mrE_map _ _ (hmr_pr _ _ _)) (fun w11 => ?_)
      refine mrE_ite _ _ _ (mrE_bind _ _ (mrE_bind _ _ (mrE_lift _ (hmr_es _ _ _ _ _)) (fun w12 =>
        mrE_ite _ _ _ (mrE_bind _ _ (mrE_map _ _ (hmr_unk _)) (fun _ => mrE_throw _)) (mrE_pure _))) (fun _ => mrE_pure _)) (mrE_pure _)
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  -- AArch64_TranslateAddress
  have htr_bind : ∀ {ε β : Type} (k : AddressDescriptor → ExceptT ε M β),
      (∀ ad, MemReify (k ad).run) →
      (∀ s ad, (IsFault ad = false →
        ad.paddress.address.toNat % 4096 = address.toNat % 4096 ∧
        (accdesc_in.acctype ≠ .AccessType_IFETCH → (accdesc_in.read = true ∨ accdesc_in.write = true) →
          ∀ i, address.toNat % 4096 + i < 4096 →
            IsEl0ReadByte s (ad.paddress.address.toNat + i) ∧
            (accdesc_in.write = true → OkWritePage s (ad.paddress.address.toNat + i)))) →
        Orig (OEL0At s) OEL0 (k ad).run) →
      Orig OEL0 OEL0 (((monadLift (AArch64_TranslateAddress address accdesc_in aligned size)) : ExceptT ε M AddressDescriptor) >>= k).run := by
    intro ε β k hmrk hk
    have heq : (((monadLift (AArch64_TranslateAddress address accdesc_in aligned size)) : ExceptT ε M AddressDescriptor) >>= k).run =
        (AArch64_TranslateAddress address accdesc_in aligned size >>= fun ad => (k ad).run) := by
      funext u; simp only [ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.bindCont, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind]
      cases AArch64_TranslateAddress address accdesc_in aligned size u <;> rfl
    rw [heq]
    exact orig_translateAddress_nf_bind hNF address accdesc_in aligned size hacc (fun ad => (k ad).run) hmrk hk
  refine htr_bind _ (fun ad => ?_) (fun hs memaddrdesc hpf => ?_)
  · refine mrE_ite _ _ _ (mrE_bind _ _ (mrE_map _ _ (hmr_unk _)) (fun _ => mrE_pure _)) ?_
    refine mrE_ite _ _ _ (mrE_bind _ _ (mrE_map _ _ (hmr_unk _)) (fun _ => mrE_pure _)) ?_
    refine mrE_bind _ _ (mrE_lift _ (mr_bind _ _ hmr_mte (fun _ => mr_pure _))) (fun w8 => ?_)
    refine mrE_ite _ _ _ (mrE_bind _ _ (mrE_bind _ _ (mrE_lift _ (hmr_ct _ _ _)) (fun w9 =>
      mrE_ite _ _ _ (mrE_bind _ _ (mrE_map _ _ (hmr_unk _)) (fun _ => mrE_throw _)) (mrE_pure _))) (fun _ => ?_)) ?_
    all_goals
      refine mrE_bind _ _ (mrE_map _ _ (hmr_pr _ _ _)) (fun w11 => ?_)
      refine mrE_ite _ _ _ (mrE_bind _ _ (mrE_bind _ _ (mrE_lift _ (hmr_es _ _ _ _ _)) (fun w12 =>
        mrE_ite _ _ _ (mrE_bind _ _ (mrE_map _ _ (hmr_unk _)) (fun _ => mrE_throw _)) (mrE_pure _))) (fun _ => mrE_pure _)) (mrE_pure _)
  refine orig_ite _ _ _
    (fun _ => orig_weaken _ (bindE origClosedE _ _ (liftE origClosedE _ (mapG origClosedE _ _ (deps.origUnkBits _))) (fun _ => pureE origClosedE _)) (fun _ _ _ h => h.2) (fun _ _ _ h => h))
    (fun _ => ?_)
  refine orig_ite (IsFault memaddrdesc = true) _ _
    (fun _ => orig_weaken _ (bindE origClosedE _ _ (liftE origClosedE _ (mapG origClosedE _ _ (deps.origUnkBits _))) (fun _ => pureE origClosedE _)) (fun _ _ _ h => h.2) (fun _ _ _ h => h))
    (fun hnfault => ?_)
  have hnf : IsFault memaddrdesc = false := Bool.eq_false_iff.mpr hnfault
  obtain ⟨hpa_mod, hpa_bytes⟩ := hpf hnf
  have hbytes : ∀ a, memaddrdesc.paddress.address.toNat ≤ a →
      a < memaddrdesc.paddress.address.toNat + size → IsEl0ReadByte hs a := by
    intro a hlo hhi
    have ⟨hr, _⟩ := hpa_bytes hdata hrw (a - memaddrdesc.paddress.address.toNat) (by omega)
    have ha : memaddrdesc.paddress.address.toNat + (a - memaddrdesc.paddress.address.toNat) = a := by omega
    rwa [ha] at hr
  have hmte_bind_at : ∀ {ε β : Type} (c : Bool) (k : Bool → ExceptT ε M β),
      (∀ b, MemReify (k b).run) → Orig (OEL0At hs) OEL0 (k false).run →
      Orig (OEL0At hs) OEL0 (((monadLift (do pure ((← do HaveMTE2Ext ()) && c) : M Bool)) : ExceptT ε M Bool) >>= k).run := by
    intro ε β c k hmrk hk
    have heq : (((monadLift (do pure ((← do HaveMTE2Ext ()) && c) : M Bool)) : ExceptT ε M Bool) >>= k).run =
        ((do pure ((← do HaveMTE2Ext ()) && c) : M Bool) >>= fun b => (k b).run) := by
      funext u; simp only [ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.bindCont, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind]
      cases ((do pure ((← do HaveMTE2Ext ()) && c) : M Bool) u) <;> rfl
    rw [heq]
    exact orig_haveMTE2_and_false_nf c (fun b => (k b).run) (fun _ _ _ h => h.2) hmrk hk
  refine hmte_bind_at accdesc_in.tagchecked _ (fun w8 => ?_) ?_
  · refine mrE_ite _ _ _ (mrE_bind _ _ (mrE_bind _ _ (mrE_lift _ (hmr_ct _ _ _)) (fun w9 =>
      mrE_ite _ _ _ (mrE_bind _ _ (mrE_map _ _ (hmr_unk _)) (fun _ => mrE_throw _)) (mrE_pure _))) (fun _ => ?_)) ?_
    all_goals
      refine mrE_bind _ _ (mrE_map _ _ (hmr_pr _ _ _)) (fun w11 => ?_)
      refine mrE_ite _ _ _ (mrE_bind _ _ (mrE_bind _ _ (mrE_lift _ (hmr_es _ _ _ _ _)) (fun w12 =>
        mrE_ite _ _ _ (mrE_bind _ _ (mrE_map _ _ (hmr_unk _)) (fun _ => mrE_throw _)) (mrE_pure _))) (fun _ => mrE_pure _)) (mrE_pure _)
  simp only [Bool.false_eq_true, ite_false]
  refine orig_weaken _ ?_ (fun _ _ _ h => h) (fun _ _ _ (h : OEL0At hs _ _ _) => h.2)
  refine bindE (origClosedAt hs) _ _ (mapE (origClosedAt hs) _ _ (liftE (origClosedAt hs) _ (orig_physMemRead_at memaddrdesc size accdesc_in none hs hbytes))) (fun w11 => ?_)
  refine iteE (origClosedAt hs) _ _ _
    (bindE (origClosedAt hs) _ _ (bindE (origClosedAt hs) _ _ (liftE (origClosedAt hs) _ (oel0At_of_oel0 (deps.origIsExtSync _ _ _ _ _))) (fun w12 =>
      iteE (origClosedAt hs) _ _ _
        (bindE (origClosedAt hs) _ _ (mapE (origClosedAt hs) _ _ (liftE (origClosedAt hs) _ (oel0At_of_oel0 (deps.origUnkBits _)))) (fun _ => throwSME (origClosedAt hs) _))
        (pureE (origClosedAt hs) _))) (fun _ => pureE (origClosedAt hs) _))
    (pureE (origClosedAt hs) _)

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
