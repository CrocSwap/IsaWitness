/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.ReadKind
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemSingleSet
public meta import Lean

@[expose] public noncomputable section
/-!
# D2731: `Orig OEL0 OEL0` for `MemAtomic`

Proves `Orig OEL0 OEL0 (MemAtomic address cmpoperand operand accdesc_in)` for in-scope EL0
atomic read-modify-write accesses (`accdesc_in.write = true`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.Translate
open IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

structure MemAtomicDeps : Prop where
  origUndefBV : ∀ l n, Orig OEL0 OEL0 (undefined_bitvector_at l n)
  origUndefStatus : ∀ l, Orig OEL0 OEL0 (undefined_PhysMemRetStatus l ())
  origHaveLSE2 : Orig OEL0 OEL0 (HaveLSE2Ext ())
  origAlignEnf : Orig OEL0 OEL0 (AlignmentEnforced ())
  origUnaligned : ∀ acc va sz, Orig OEL0 OEL0 (AArch64_UnalignedAccessFaults acc va sz)
  origAbort : ∀ va f, Orig OTT OFF (AArch64_Abort va f)
  origAlignFault : ∀ acc, Orig OEL0 OEL0 (AlignmentFault acc)
  origExtRead : ∀ st d sz acc, Orig OEL0 OEL0 (HandleExternalReadAbort st d sz acc)
  origExtWrite : ∀ st d sz acc, Orig OEL0 OEL0 (HandleExternalWriteAbort st d sz acc)
  origBigEndian : ∀ t, Orig OEL0 OEL0 (BigEndian t)
  origHaveMTEStoreOnly : Orig OEL0 OEL0 (HaveMTEStoreOnlyExt ())
  origStoreOnlyTC : ∀ el, Orig OEL0 OEL0 (StoreOnlyTagCheckingEnabled el)
  origCU : ∀ u, Orig OEL0 OEL0 (ConstrainUnpredictableBool u)
  mrTagChecked : ∀ va acc, MemReify (AArch64_AccessIsTagChecked va acc)
  mrCheckTag : ∀ d acc pt, MemReify (AArch64_CheckTag d acc pt)
  mrTagFault : ∀ va acc, MemReify (AArch64_TagCheckFault va acc)
  mrSpeLS : ∀ l acc d, MemReify (SPESampleLoadStore l acc d)

private theorem size_cases_at (bytes : Nat)
    (h : ((bytes == 1) || ((bytes == 2) || ((bytes == 4) || ((bytes == 8) || (bytes == 16))))) = true) :
    bytes = 1 ∨ bytes = 2 ∨ bytes = 4 ∨ bytes = 8 ∨ bytes = 16 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h; omega

private theorem atomic_tagchecked_post (b : Bool) (acc0 : AccessDescriptor) (u t : St) (r : AccessDescriptor)
    (h : (if b = true then EStateM.bind (ConstrainUnpredictableBool Unpredictable.Unpredictable_STOREONLYTAGCHECKEDCAS)
      (fun w => EStateM.pure { acc0 with tagchecked := w }) else EStateM.pure acc0) u = .ok r t) :
    r.acctype = acc0.acctype := by
  cases b with
  | false => simp only [Bool.false_eq_true, ite_false, EStateM.pure, EStateM.Result.ok.injEq] at h; rw [← h.1]
  | true =>
    simp only [ite_true, EStateM.bind, EStateM.pure] at h
    cases hcu : ConstrainUnpredictableBool Unpredictable.Unpredictable_STOREONLYTAGCHECKEDCAS u with
    | error _ _ => rw [hcu] at h; cases h
    | ok bcu tcu => rw [hcu] at h; cases h; rfl

private theorem bind_pure_at {A B : OPred} {α β : Type} (a : α) (f : α → M β)
    (h : Orig A B (f a)) : Orig A B ((pure a : M α) >>= f) := h

/-- When `accdesc.atomicop = true` and `AArch64_UnalignedAccessFaults` returns `false`,
`AllInAlignedQuantity address bytes 16 = true`, hence `[address, address + bytes)` lies in one
4 KiB page. -/
private theorem unalignedAccessFaults_false_page (accdesc : AccessDescriptor)
    (address : BitVec 64) (bytes : Nat)
    (hat : accdesc.atomicop = true)
    (hsz : bytes = 1 ∨ bytes = 2 ∨ bytes = 4 ∨ bytes = 8 ∨ bytes = 16)
    (u t : St)
    (hres : AArch64_UnalignedAccessFaults accdesc address bytes u = .ok false t) :
    address.toNat % 4096 + bytes ≤ 4096 := by
  unfold AArch64_UnalignedAccessFaults at hres
  dsimp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at hres
  cases h0 : AlignmentEnforced () u with
  | error _ _ => rw [h0] at hres; cases hres
  | ok b0 t0 =>
    rw [h0] at hres; dsimp only at hres
    cases b0 with
    | true => simp only [ite_true, Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hres; cases hres.1
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hres
      by_cases hgcs : BEq.beq accdesc.acctype AccessType.AccessType_GCS = true
      · rw [ite_eq_left hgcs] at hres; simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hres; cases hres.1
      · rw [ite_eq_right hgcs] at hres
        by_cases hrcw : accdesc.rcw = true
        · rw [ite_eq_left hrcw] at hres; simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hres; cases hres.1
        · rw [ite_eq_right hrcw] at hres
          by_cases hls : accdesc.ls64 = true
          · rw [ite_eq_left hls] at hres; simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hres; cases hres.1
          · rw [ite_eq_right hls] at hres
            have hea : (accdesc.exclusive || accdesc.atomicop) = true := by simp [hat]
            rw [ite_eq_left hea] at hres
            dsimp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at hres
            cases h1 : HaveLSE2Ext () t0 with
            | error _ _ => rw [h1] at hres; cases hres
            | ok lse2 t1 =>
              rw [h1] at hres; dsimp only at hres
              cases lse2 with
              | false => simp only [Bool.not_false, ite_true, Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hres; cases hres.1
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hres
                unfold AllInAlignedQuantity at hres
                have hle : ((bytes : Int) ≤b 16) = true := by
                  rcases hsz with rfl | rfl | rfl | rfl | rfl <;> decide
                simp only [hle, ArmFull.assert, PreSail.assert, ite_true, Bind.bind, EStateM.bind,
                  Pure.pure, EStateM.pure, EStateM.Result.ok.injEq, Bool.not_eq_false'] at hres
                exact page_bound_of_allInAligned16 address bytes hsz hres.1

/-- Proves `Orig OEL0 OEL0 (MemAtomic ...)` for in-scope EL0 atomic RMW accesses. -/
theorem orig_memAtomic {k_size : Nat} (hTE : SupplyTranslateEquiv) (deps : MemAtomicDeps)
    (address : BitVec 64) (cmpoperand operand : BitVec k_size) (accdesc_in : AccessDescriptor)
    (hacc : AccInScopeV2 accdesc_in)
    (hdata : accdesc_in.acctype ≠ .AccessType_IFETCH)
    (hwrite : accdesc_in.write = true) :
    Orig OEL0 OEL0 (MemAtomic address cmpoperand operand accdesc_in) := by
  have hnonTTW := nonTTW_of_accInScopeV2 hacc
  have hmr_physR : ∀ d sz a, MemReify (PhysMemRead d sz a none) := fun d sz a =>
    (SSDirect.ArmFull.Functions.PhysMemRead d sz a none).1
  have hmr_physW : ∀ d sz a v, MemReify (PhysMemWrite d sz a none v) := fun d sz a v =>
    (SSDirect.ArmFull.Functions.PhysMemWrite d sz a none v).1
  have hmr_tr : ∀ va a al sz, MemReify (AArch64_TranslateAddress va a al sz) := fun va a al sz =>
    (translateAddress_sideSync va a al sz).1
  have hmr_ubv : ∀ l n, MemReify (undefined_bitvector_at l n) := fun l n => (deps.origUndefBV l n).1
  have hmr_us : ∀ l u, MemReify (undefined_PhysMemRetStatus l u) := fun l _ => (deps.origUndefStatus l).1
  have hmr_un : ∀ a va sz, MemReify (AArch64_UnalignedAccessFaults a va sz) := fun a va sz => (deps.origUnaligned a va sz).1
  have hmr_ab : ∀ va f, MemReify (AArch64_Abort va f) := fun va f => (deps.origAbort va f).1
  have hmr_af : ∀ a, MemReify (AlignmentFault a) := fun a => (deps.origAlignFault a).1
  have hmr_er : ∀ st d sz a, MemReify (HandleExternalReadAbort st d sz a) := fun st d sz a => (deps.origExtRead st d sz a).1
  have hmr_ew : ∀ st d sz a, MemReify (HandleExternalWriteAbort st d sz a) := fun st d sz a => (deps.origExtWrite st d sz a).1
  have hmr_be : ∀ t, MemReify (BigEndian t) := fun t => (deps.origBigEndian t).1
  have hmr_mso : ∀ u, MemReify (HaveMTEStoreOnlyExt u) := fun _ => deps.origHaveMTEStoreOnly.1
  have hmr_stc : ∀ el, MemReify (StoreOnlyTagCheckingEnabled el) := fun el => (deps.origStoreOnlyTC el).1
  have hmr_cu : ∀ u, MemReify (ConstrainUnpredictableBool u) := fun u => (deps.origCU u).1
  have hmr_tc := deps.mrTagChecked
  have hmr_ct := deps.mrCheckTag
  have hmr_tf := deps.mrTagFault
  have hmr_sp := deps.mrSpeLS
  unfold MemAtomic
  refine orig_assert_bind _ _ _ ?_ (fun hat => ?_); · mr_auto
  dsimp only
  refine orig_assert_bind _ _ _ ?_ (fun hsz_b => ?_); · mr_auto
  have hsz := size_cases_at _ hsz_b
  refine orig_bind OEL0 _ _ (mapG origClosedE _ _ (orig_bind OEL0 _ _ (orig_occ _ ors_EE) (fun l => deps.origUndefBV l _))) (fun _ => ?_)
  refine orig_bind OEL0 _ _ (mapG origClosedE _ _ (orig_bind OEL0 _ _ (orig_occ _ ors_EE) (fun l => deps.origUndefBV l _))) (fun _ => ?_)
  refine orig_haveMTE2_and_bind accdesc_in.tagchecked _ (oimp_refl OEL0) ?_ ?_; · intro _; mr_auto
  simp only [Bool.false_eq_true, ite_false]
  refine bind_pure_at _ _ ?_
  -- Alignment check: either aligned (direct page bound) or UnalignedAccessFaults returns false (page bound) or true (aborts!)
  let bytes : Nat := Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length operand) 8)
  refine orig_bind_post (B := OEL0)
    (if (!IsAligned__1 address bytes : Bool) then AArch64_UnalignedAccessFaults accdesc_in address bytes else pure false)
    _ (fun w4 => w4 = false → address.toNat % 4096 + bytes ≤ 4096) ?_ ?_ ?_ (fun w4 hw4 => ?_)
  · exact orig_ite _ _ _ (fun _ => deps.origUnaligned _ _ _) (fun _ => orig_pure _ ors_EE)
  · intro _ _ u _ _ r t hr hrf
    subst hrf
    by_cases hal : (!IsAligned__1 address bytes) = true
    · rw [ite_eq_left hal] at hr
      exact unalignedAccessFaults_false_page accdesc_in address bytes hat hsz u t hr
    · have hal_t : IsAligned__1 address bytes = true := by
        cases h : IsAligned__1 address bytes <;> simp_all
      exact page_bound_of_isAligned address bytes hsz hal_t
  · intro _; mr_auto
  · by_cases hw4t : w4 = true
    · rw [ite_eq_left hw4t]
      exact orig_bind OFF _ _
        (orig_bind OEL0 _ _ (deps.origAlignFault _) (fun f => orig_weaken _ (deps.origAbort _ f) oimp_ET (oimp_refl OFF)))
        (fun _ => ⟨by mr_auto, fun _ _ _ h => h.elim⟩)
    · have hw4f : w4 = false := Bool.eq_false_iff.mpr hw4t
      have hpage : address.toNat % 4096 + bytes ≤ 4096 := hw4 hw4f
      rw [ite_eq_right hw4t]
      -- AArch64_TranslateAddress
      refine orig_translateAddress_bind hTE address accdesc_in (IsAligned__1 address bytes) (Sail.BitVec.length operand) hacc _ ?_ ?_; · intro _; mr_auto
      intro hs memaddrdesc hpf
      by_cases hflt : IsFault memaddrdesc = true
      · rw [ite_eq_left hflt]
        exact orig_bind OFF _ _ (oel0At_of_oel0_off (deps.origAbort _ _)) (fun _ =>
          ⟨by mr_auto, fun _ _ _ h => h.elim⟩)
      · have hnf : IsFault memaddrdesc = false := Bool.eq_false_iff.mpr hflt
        rw [ite_eq_right hflt]
        obtain ⟨hpa_mod, hpage_ok⟩ := hpf hnf
        have hbytes : ∀ a, memaddrdesc.paddress.address.toNat ≤ a →
            a < memaddrdesc.paddress.address.toNat + bytes → OkWritePage hs a ∧ IsEl0ReadByte hs a := by
          intro a hlo hhi
          have hi : address.toNat % 4096 + (a - memaddrdesc.paddress.address.toNat) < 4096 := by omega
          have h1 := hpage_ok hdata (Or.inr hwrite) (a - memaddrdesc.paddress.address.toNat) hi
          rw [Nat.add_sub_cancel' hlo] at h1
          exact ⟨h1.2 hwrite, h1.1⟩
        -- MTE2 check (w__11) = false
        have hba : ∀ {α β γ : Type} (p : M α) (f : α → M β) (g : β → M γ),
            Orig (OEL0At hs) OEL0 (p >>= fun a => f a >>= g) → Orig (OEL0At hs) OEL0 ((p >>= f) >>= g) := by
          intro α β γ p f g h
          have he : ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := by
            funext u; simp only [Bind.bind, EStateM.bind]; cases p u <;> rfl
          rw [he]; exact h
        refine hba _ _ _ ?_
        have h_mte2 : ∀ {β : Type} (f : Bool → M β), (∀ b, MemReify (f b)) → Orig (OEL0At hs) OEL0 (f false) → Orig (OEL0At hs) OEL0 (HaveMTE2Ext () >>= f) := by
          intro β f hmr hf
          refine ⟨mr_bind _ _ mr_haveMTE2 hmr, fun s m u hu hside => ?_⟩
          have hfeq : (GetElem?.getElem! (Register.FeatureImpl.get u.regs) (Sail.Int.toNatChecked (num_of_Feature .FEAT_MTE2))) = false := by
            have h1 := hu.2.1.noMTE2; unfold featureAt at h1
            change u.regs.FeatureImpl[Sail.Int.toNatChecked (num_of_Feature .FEAT_MTE2)]! = false
            rw [← hu.2.2.2.1.feat]; exact h1
          have he : (HaveMTE2Ext () >>= f) u = f false u := by
            unfold HaveMTE2Ext IsFeatureImplemented
            change f (GetElem?.getElem! (Register.FeatureImpl.get u.regs) (Sail.Int.toNatChecked (num_of_Feature .FEAT_MTE2))) u = f false u
            rw [hfeq]
          rw [he] at hside ⊢; exact hf.2 s m u hu hside
        refine h_mte2 _ ?_ ?_; · intro _; mr_auto
        simp only [Bool.false_and]
        refine bind_pure_at _ _ ?_
        simp only [Bool.false_eq_true, ite_false]
        refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefStatus l))) (fun _ => ?_)
        refine orig_assert_bind _ _ _ ?_ (fun _ => ?_); · mr_auto
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_physMemRead_at memaddrdesc bytes { accdesc_in with relsc := false } none hs (fun a hlo hhi => (hbytes a hlo hhi).2))) (fun w13 => ?_)
        refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => ?_)) (fun _ => ?_)
        all_goals
          refine orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origBigEndian _)) (fun _ => ?_)
          -- w__17 MTEStoreOnly check: preserves accdesc.acctype = accdesc_in.acctype (only tagchecked can change!)
          refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 deps.origHaveMTEStoreOnly) (fun b =>
            orig_ite _ _ _ (fun _ => oel0At_of_oel0 (deps.origStoreOnlyTC _)) (fun _ => orig_pure _ (ors_at hs)))) (fun w17 => ?_)
          refine orig_bind_post (B := OEL0At hs) _ _ (fun acc => acc.acctype = accdesc_in.acctype) ?_ ?_ ?_ (fun acc hacc_eq => ?_)
          · refine orig_ite _ _ _ (fun _ => ?_) (fun _ => orig_pure _ (ors_at hs))
            refine orig_bind (OEL0At hs) _ _ (orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origCU _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))) (fun acc1 => ?_)
            refine orig_haveMTE2_and_bind acc1.tagchecked _ (oel0At_to_oel0 (hs := hs)) ?_ ?_; · intro _; mr_auto
            simp only [Bool.false_eq_true, ite_false]
            exact orig_pure _ (ors_at hs)
          · intro s m u hu _ r t hr
            rcases hu with ⟨rfl, ho⟩
            cases w17 with
            | false => simp only [Bool.false_eq_true, ite_false, Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hr; rw [hr.1]
            | true =>
              simp only [ite_true] at hr
              dsimp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at hr
              split at hr
              · rename_i acc1 t1 hacc1
                have h1eq : acc1.acctype = accdesc_in.acctype := atomic_tagchecked_post _ accdesc_in u t1 acc1 hacc1
                try dsimp only [EStateM.bind, EStateM.pure] at hr
                cases h20 : HaveMTE2Ext () t1 with
                | error _ _ => rw [h20] at hr; cases hr
                | ok b20 t20 =>
                  rw [h20] at hr; try dsimp only [EStateM.bind, EStateM.pure] at hr
                  split at hr
                  · try dsimp only [EStateM.bind, EStateM.pure] at hr
                    cases hct : AArch64_CheckTag memaddrdesc acc1 (AArch64_PhysicalTag address) t20 with
                    | error _ _ => rw [hct] at hr; cases hr
                    | ok b21 t21 =>
                      rw [hct] at hr; try dsimp only [EStateM.bind, EStateM.pure] at hr
                      split at hr
                      · try dsimp only [EStateM.bind, EStateM.pure] at hr
                        cases htf : AArch64_TagCheckFault address { acc1 with read := false } t21 with
                        | error _ _ => rw [htf] at hr; cases hr
                        | ok _ t22 => rw [htf] at hr; cases hr; exact h1eq
                      · cases hr; exact h1eq
                  · cases hr; exact h1eq
              · cases hr
          · intro _; mr_auto
          · have hnonTTW_acc : ∀ u, AccessDescriptor_to_Access_kind { acc with acqsc := false } ≠ .AK_ttw u := by
              apply IsaWitness.ReadKind.notWalk
              change acc.acctype ≠ _
              rw [hacc_eq]
              rcases hacc.2.2.1 with hk | hk | hk | hk <;> rw [hk] <;> exact fun e => by cases e
            refine orig_weaken _ ?_ (oimp_refl (OEL0At hs)) (oel0At_to_oel0 (hs := hs))
            refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
            · refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origBigEndian _)) (fun _ =>
                orig_bind (OEL0At hs) _ _ (orig_physMemWrite_at memaddrdesc bytes { acc with acqsc := false } none _ hs hnonTTW_acc hbytes) (fun _ =>
                  orig_ite _ _ _ (fun _ => oel0At_of_oel0 (deps.origExtWrite _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))))) (fun _ => ?_)
              refine orig_readIdle_bind _ (fun _ _ _ h => oel0_idle h.2) ?_ ?_; · intro _; mr_auto
              simp only [Bool.false_eq_true, ite_false]
              exact orig_pure _ (ors_at hs)
            · refine orig_readIdle_bind _ (fun _ _ _ h => oel0_idle h.2) ?_ ?_; · intro _; mr_auto
              simp only [Bool.false_eq_true, ite_false]
              exact orig_pure _ (ors_at hs)
end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
