/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.ReadKind
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemSingle
public meta import Lean

@[expose] public noncomputable section
/-!
# D2731: `Orig OEL0 OEL0` for `AArch64_MemSingle_set__1`

Mirror of `orig_memSingle_read` (`Origins/MemSingle.lean`) for EL0 data writes, proving both
`OkWritePage hs` and `IsEl0ReadByte hs` on every written byte.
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

theorem nonTTW_of_accInScopeV2 {acc : AccessDescriptor} (hacc : AccInScopeV2 acc) :
    ∀ u, AccessDescriptor_to_Access_kind acc ≠ .AK_ttw u := by
  apply IsaWitness.ReadKind.notWalk
  rcases hacc.2.2.1 with hk | hk | hk | hk <;> rw [hk] <;> exact fun e => by cases e

structure MemSingleSetDeps : Prop where
  origUndefBV : ∀ l n, Orig OEL0 OEL0 (undefined_bitvector_at l n)
  origUndefBool : ∀ l, Orig OEL0 OEL0 (undefined_bool_at l ())
  origUndefStatus : ∀ l, Orig OEL0 OEL0 (undefined_PhysMemRetStatus l ())
  origHaveLSE2 : Orig OEL0 OEL0 (HaveLSE2Ext ())
  origAbort : ∀ va f, Orig OTT OFF (AArch64_Abort va f)
  origAlignFault : ∀ acc, Orig OEL0 OEL0 (AlignmentFault acc)
  origCU : ∀ u, Orig OEL0 OEL0 (ConstrainUnpredictableBool u)
  origImpdef : ∀ s, Orig OEL0 OEL0 (__IMPDEF_boolean s)
  origExtWrite : ∀ st d sz acc, Orig OEL0 OEL0 (HandleExternalWriteAbort st d sz acc)
  mrTagChecked : ∀ va acc, MemReify (AArch64_AccessIsTagChecked va acc)
  mrFailTx : ∀ f b, MemReify (FailTransaction f b)
  mrCheckTag : ∀ d acc pt, MemReify (AArch64_CheckTag d acc pt)
  mrTagFault : ∀ va acc, MemReify (AArch64_TagCheckFault va acc)
  mrSpeLS : ∀ l acc d, MemReify (SPESampleLoadStore l acc d)
  mrMemHasTx : ∀ ma, MemReify (MemHasTransactionalAccess ma)

private theorem size_cases_set (size : Nat)
    (h : ((size == 1) || ((size == 2) || ((size == 4) || ((size == 8) || (size == 16))))) = true) :
    size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h; omega

private theorem addInt_toNat_set (pa : BitVec 56) (k : Nat) (hlt : pa.toNat + k < 2 ^ 56) :
    (BitVec.addInt pa (k : Int)).toNat = pa.toNat + k := by
  simp only [BitVec.addInt, BitVec.toNat_add, BitVec.toNat_ofInt]
  have hcast : ((k : Int) % (2 ^ 56 : Nat)).toNat = k := by omega
  rw [hcast, Nat.mod_eq_of_lt hlt]

private theorem bind_assoc_set {A B : OPred} {α β γ : Type}
    (p : M α) (f : α → M β) (g : β → M γ)
    (h : Orig A B (p >>= fun a => f a >>= g)) :
    Orig A B ((p >>= f) >>= g) := by
  have he : ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := by
    funext s; simp only [Bind.bind, EStateM.bind]; cases p s <;> rfl
  rw [he]; exact h

private theorem bind_pure_set {A B : OPred} {α β : Type} (a : α) (f : α → M β)
    (h : Orig A B (f a)) : Orig A B ((pure a : M α) >>= f) := h

/-- Proves `Orig OEL0 OEL0 (AArch64_MemSingle_set__1 ...)` for in-scope EL0 data writes. -/
theorem orig_memSingle_set (hTE : SupplyTranslateEquiv) (deps : MemSingleSetDeps)
    (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool) (value_name : BitVec (size * 8))
    (hacc : AccInScopeV2 accdesc_in)
    (hdata : accdesc_in.acctype ≠ .AccessType_IFETCH)
    (hwrite : accdesc_in.write = true) :
    Orig OEL0 OEL0 (AArch64_MemSingle_set__1 address size accdesc_in aligned ispair value_name) := by
  have hnonTTW := nonTTW_of_accInScopeV2 hacc
  have hmr_phys : ∀ d sz a v, MemReify (PhysMemWrite d sz a none v) := fun d sz a v =>
    (SSDirect.ArmFull.Functions.PhysMemWrite d sz a none v).1
  have hmr_tr : ∀ va a al sz, MemReify (AArch64_TranslateAddress va a al sz) := fun va a al sz =>
    (translateAddress_sideSync va a al sz).1
  have hmr_ubv : ∀ l n, MemReify (undefined_bitvector_at l n) := fun l n => (deps.origUndefBV l n).1
  have hmr_ub : ∀ l u, MemReify (undefined_bool_at l u) := fun l _ => (deps.origUndefBool l).1
  have hmr_us : ∀ l u, MemReify (undefined_PhysMemRetStatus l u) := fun l _ => (deps.origUndefStatus l).1
  have hmr_lse2 : ∀ u, MemReify (HaveLSE2Ext u) := fun _ => deps.origHaveLSE2.1
  have hmr_ab : ∀ va f, MemReify (AArch64_Abort va f) := fun va f => (deps.origAbort va f).1
  have hmr_af : ∀ a, MemReify (AlignmentFault a) := fun a => (deps.origAlignFault a).1
  have hmr_cu : ∀ u, MemReify (ConstrainUnpredictableBool u) := fun u => (deps.origCU u).1
  have hmr_imp : ∀ s, MemReify (__IMPDEF_boolean s) := fun s => (deps.origImpdef s).1
  have hmr_ew : ∀ st d sz a, MemReify (HandleExternalWriteAbort st d sz a) := fun st d sz a => (deps.origExtWrite st d sz a).1
  have hmr_tc := deps.mrTagChecked
  have hmr_ft := deps.mrFailTx
  have hmr_ct := deps.mrCheckTag
  have hmr_tf := deps.mrTagFault
  have hmr_sp := deps.mrSpeLS
  have hmr_tx := deps.mrMemHasTx
  unfold AArch64_MemSingle_set__1
  refine orig_assert_bind _ _ _ ?_ (fun hsz_b => ?_); · mr_auto
  have hsz := size_cases_set size hsz_b
  refine orig_bind OEL0 _ _ deps.origHaveLSE2 (fun w0 => ?_)
  suffices hpost : address.toNat % 4096 + size ≤ 4096 → _ by
    refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · refine bind_assoc_set _ _ _ ?_
      unfold AllInAlignedQuantity
      refine bind_assoc_set _ _ _ ?_
      refine orig_assert_bind _ _ _ ?_ (fun _ => ?_); · mr_auto
      refine bind_pure_set _ _ ?_
      refine orig_assert_bind _ _ _ ?_ (fun hal => hpost (page_bound_of_allInAligned16 address size hsz hal)); mr_auto
    · refine orig_assert_bind _ _ _ ?_ (fun hal => hpost (page_bound_of_isAligned address size hsz hal)); mr_auto
  intro hpage
  refine orig_haveMTE2_and_bind accdesc_in.tagchecked _ (oimp_refl OEL0) ?_ ?_; · intro _; mr_auto
  simp only [Bool.false_eq_true, ite_false]
  refine bind_pure_set _ _ ?_
  refine orig_translateAddress_bind hTE address accdesc_in aligned size hacc _ ?_ ?_; · intro _; mr_auto
  intro hs memaddrdesc hpf
  by_cases hflt : IsFault memaddrdesc = true
  · rw [ite_eq_left hflt]
    exact orig_bind OFF _ _ (oel0At_of_oel0_off (deps.origAbort _ _)) (fun _ =>
      ⟨by mr_auto, fun _ _ _ h => h.elim⟩)
  · have hnf : IsFault memaddrdesc = false := Bool.eq_false_iff.mpr hflt
    rw [ite_eq_right hflt]
    obtain ⟨hpa_mod, hpage_ok⟩ := hpf hnf
    have hpa_lt : memaddrdesc.paddress.address.toNat + size ≤ 2 ^ 56 := by
      have := memaddrdesc.paddress.address.isLt; omega
    have hbytes : ∀ a, memaddrdesc.paddress.address.toNat ≤ a →
        a < memaddrdesc.paddress.address.toNat + size → OkWritePage hs a ∧ IsEl0ReadByte hs a := by
      intro a hlo hhi
      have hi : address.toNat % 4096 + (a - memaddrdesc.paddress.address.toNat) < 4096 := by omega
      have h1 := hpage_ok hdata (Or.inr hwrite) (a - memaddrdesc.paddress.address.toNat) hi
      rw [Nat.add_sub_cancel' hlo] at h1
      exact ⟨h1.2 hwrite, h1.1⟩
    refine orig_haveTME_bind _ oel0At_to_oel0 ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    refine orig_haveMTE2_and_bind accdesc_in.tagchecked _ oel0At_to_oel0 ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    refine orig_readIdle_bind _ (fun _ _ _ h => oel0_idle h.2) ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefStatus l))) (fun memstatus0 => ?_)
    refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBool l))) (fun atomic0 => ?_)
    refine orig_bind (OEL0At hs) _ _ (orig_ite _ _ _ (fun _ => orig_pure _ (ors_at hs)) (fun _ =>
      orig_ite _ _ _ (fun _ =>
        orig_bind (OEL0At hs) _ _ (orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origCU _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))) (fun _ =>
        orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origAlignFault _)) (fun _ => orig_bind OFF _ _ (oel0At_of_oel0_off (deps.origAbort _ _)) (fun _ => orig_pure _ (fun _ _ _ _ h _ => h.elim)))) (fun _ => orig_pure _ (ors_at hs))))
      (fun _ => orig_ite _ _ _ (fun _ => orig_pure _ (ors_at hs)) (fun _ => oel0At_of_oel0 (deps.origImpdef _))))) (fun atomic => ?_)
    refine orig_weaken _ ?_ (oimp_refl (OEL0At hs)) (oel0At_to_oel0 (hs := hs))
    refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · -- Branch 1: atomic PhysMemWrite
      refine orig_bind (OEL0At hs) _ _ (orig_physMemWrite_at memaddrdesc size accdesc_in none _ hs hnonTTW hbytes) (fun ms => ?_)
      exact orig_ite _ _ _ (fun _ => oel0At_of_oel0 (deps.origExtWrite _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))
    · refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
      · -- Branch 2: aligned pair (two halfsize PhysMemWrites)
        refine orig_assert_bind _ _ _ ?_ (fun hsz816 => ?_); · mr_auto
        have hhalf : Sail.Int.toNatChecked (Int.ediv size 2) = size / 2 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hsz816
          rcases hsz816 with rfl | rfl <;> decide
        have hhalf_pos : size = 8 ∨ size = 16 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hsz816; exact hsz816
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBV l _)))) (fun _ => ?_)
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBV l _)))) (fun _ => ?_)
        refine orig_bind (OEL0At hs) _ _ (orig_physMemWrite_at memaddrdesc _ accdesc_in none _ hs hnonTTW (fun a hlo hhi => hbytes a hlo (by omega))) (fun _ => ?_)
        refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtWrite _ _ _ _)) (fun _ => ?_)) (fun _ => ?_)
        all_goals
          refine orig_bind (OEL0At hs) _ _ (orig_physMemWrite_at _ _ accdesc_in none _ hs hnonTTW (fun a hlo hhi => ?_)) (fun _ => ?_)
          · dsimp only at hlo hhi
            rw [show (BitVec.addInt memaddrdesc.paddress.address (Sail.Int.toNatChecked (Int.ediv size 2) : Int)).toNat = memaddrdesc.paddress.address.toNat + size / 2 by rw [hhalf]; exact addInt_toNat_set memaddrdesc.paddress.address (size / 2) (by omega)] at hlo hhi
            exact hbytes a (by omega) (by omega)
          · exact orig_ite _ _ _ (fun _ => oel0At_of_oel0 (deps.origExtWrite _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))
      · -- Branch 3: byte-by-byte loop `for i in [0 : size - 1 : 1]i`
        refine orig_bind (OEL0At hs) _ _ ?_ (fun _ => orig_pure _ (ors_at hs))
        refine orig_bind (OEL0At hs) _ _ ?_ (fun _ => orig_pure _ (ors_at hs))
        show Orig (OEL0At hs) (OEL0At hs) (IntRange.forIn' _ _ _)
        unfold IntRange.forIn'
        have hup : Sail.Int.toNatChecked ((size : Int) -i 1) = size - 1 := by
          rcases hsz with rfl | rfl | rfl | rfl | rfl <;> decide
        refine orig_intLoop_inv (ors_at hs)
          (fun i lv => 0 ≤ i ∧ i ≤ size ∧ (i < size → lv.1.paddress.address.toNat = memaddrdesc.paddress.address.toNat + i.toNat))
          _ _ ?_ (fun i hi lv hinv => ?_) _ _ _ ⟨by dsimp; omega, by dsimp; omega, fun _ => by simp⟩
        · intro _ _ _; mr_auto
        obtain ⟨hi0, hisz, hpa_cur⟩ := hinv
        have hi_lt : i.toNat < size := by
          simp only [Membership.mem] at hi
          have hhi := hi.1.2
          rw [hup] at hhi
          omega
        have hpa_cur1 : lv.1.paddress.address.toNat = memaddrdesc.paddress.address.toNat + i.toNat := hpa_cur (by omega)
        have hbyte_i : ∀ a, lv.1.paddress.address.toNat ≤ a → a < lv.1.paddress.address.toNat + 1 → OkWritePage hs a ∧ IsEl0ReadByte hs a := by
          intro a hlo hhi
          exact hbytes a (by omega) (by omega)
        have hstep_orig : Orig (OEL0At hs) (OEL0At hs) (do
            let w__17 ← PhysMemWrite lv.1 1 accdesc_in none
              (Sail.BitVec.castWidth (Sail.BitVec.extractLsb value_name
                (Sail.Int.toNatChecked ((8 *i i) +i 7)) (Sail.Int.toNatChecked (8 *i i))))
            if (IsFault__2 w__17 : Bool) then HandleExternalWriteAbort w__17 lv.1 1 accdesc_in else pure ()
            pure (ForInStep.yield ({ lv.1 with paddress := { lv.1.paddress with address := BitVec.addInt lv.1.paddress.address 1 } }, w__17))) := by
          refine orig_bind (OEL0At hs) _ _ (orig_physMemWrite_at lv.1 1 accdesc_in none _ hs hnonTTW hbyte_i) (fun w17 => ?_)
          exact orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtWrite _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))
        refine ⟨hstep_orig, fun _ _ _ _ _ r t hr => ?_⟩
        dsimp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at hr
        cases hp1 : PhysMemWrite lv.1 1 accdesc_in none
            (Sail.BitVec.castWidth (Sail.BitVec.extractLsb value_name
              (Sail.Int.toNatChecked ((8 *i i) +i 7)) (Sail.Int.toNatChecked (8 *i i)))) _ with
        | error _ _ => rw [hp1] at hr; cases hr
        | ok w17 t1 =>
          rw [hp1] at hr; dsimp only at hr
          by_cases hf2 : IsFault__2 w17 = true
          · rw [ite_eq_left hf2] at hr; dsimp only [EStateM.bind] at hr
            cases hp2 : HandleExternalWriteAbort w17 lv.1 1 accdesc_in t1 with
            | error _ _ => rw [hp2] at hr; cases hr
            | ok _ t2 =>
              rw [hp2] at hr; dsimp only [EStateM.bind, EStateM.pure] at hr
              simp only [EStateM.Result.ok.injEq] at hr
              rcases hr with ⟨rfl, _⟩
              dsimp only
              refine ⟨by omega, by omega, fun hi_next => ?_⟩
              rw [show (BitVec.addInt lv.1.paddress.address 1).toNat = lv.1.paddress.address.toNat + 1 from by simpa using addInt_toNat_set lv.1.paddress.address 1 (by omega), hpa_cur1]
              omega
          · rw [ite_eq_right hf2] at hr; dsimp only [EStateM.bind, EStateM.pure] at hr
            simp only [EStateM.Result.ok.injEq] at hr
            rcases hr with ⟨rfl, _⟩
            dsimp only
            refine ⟨by omega, by omega, fun hi_next => ?_⟩
            rw [show (BitVec.addInt lv.1.paddress.address 1).toNat = lv.1.paddress.address.toNat + 1 from by simpa using addInt_toNat_set lv.1.paddress.address 1 (by omega), hpa_cur1]
            omega

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
