/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemSingle
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemSingleNF
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.DcZero
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Builders
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Cone.C008

@[expose] public noncomputable section
/-!
# D2731 / D2739 / D2753: Complete memory-leaf `Orig` proofs (IFETCH/NF/FF, `MemNF_read`, `TagMemZero`/`MemZero`)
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

private abbrev ofS (hSup : OriginsSupply) {α : Type} {p : M α} (h : OrigS OEL0S OEL0S OEL0S p) : Orig OEL0 OEL0 p := orig_oel0_of_oel0S hSup (orig_of_origS h)

/-! ## 1. `AArch64_MemSingle_read__1` for `accReadOrFetchNFB` (IFETCH + NF/FF + data reads) -/

private theorem orig_physMemRead_at_or_ifetch
    (origReadGIC : ∀ off, Orig OEL0 OEL0 (__ReadGIC off))
    (desc : AddressDescriptor) (size : Nat)
    (accdesc : AccessDescriptor) (ti : Option TranslationInfo) (hs : State)
    (hbytes : accdesc.acctype ≠ .AccessType_IFETCH →
      ∀ a, desc.paddress.address.toNat ≤ a → a < desc.paddress.address.toNat + size →
        IsEl0ReadByte hs a) :
    Orig (OEL0At hs) (OEL0At hs) (PhysMemRead desc size accdesc ti) := by
  by_cases hif : accdesc.acctype = .AccessType_IFETCH
  · exact oel0At_of_oel0 (orig_physMemRead_ifetch origReadGIC desc size accdesc ti hif)
  · exact orig_physMemRead_at desc size accdesc ti hs (hbytes hif)

private theorem size_cases_of_assert_all (size : Nat)
    (h : ((size == 1) || ((size == 2) || ((size == 4) || ((size == 8) || (size == 16))))) = true) :
    size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

private theorem addInt_toNat_eq_all (pa : BitVec 56) (k : Nat) (hlt : pa.toNat + k < 2 ^ 56) :
    (BitVec.addInt pa (k : Int)).toNat = pa.toNat + k := by
  simp only [BitVec.addInt, BitVec.toNat_add, BitVec.toNat_ofInt]
  have hcast : ((k : Int) % (2 ^ 56 : Nat)).toNat = k := by omega
  rw [hcast, Nat.mod_eq_of_lt hlt]

private theorem addInt1_toNat_eq_all (pa : BitVec 56) (hlt : pa.toNat + 1 < 2 ^ 56) :
    (BitVec.addInt pa 1).toNat = pa.toNat + 1 := by
  simpa using addInt_toNat_eq_all pa 1 hlt

private theorem bind_assoc_orig_all {A B : OPred} {α β γ : Type}
    (p : M α) (f : α → M β) (g : β → M γ)
    (h : Orig A B (p >>= fun a => f a >>= g)) :
    Orig A B ((p >>= f) >>= g) := by
  have he : ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := by
    funext s; simp only [Bind.bind, EStateM.bind]; cases p s <;> rfl
  rw [he]; exact h

private theorem bind_pure_orig_all {A B : OPred} {α β : Type} (a : α) (f : α → M β)
    (h : Orig A B (f a)) : Orig A B ((pure a : M α) >>= f) := h

private theorem accInScopeNFB_of_readOrFetch {acc : AccessDescriptor}
    (h : accReadOrFetchNFB acc = true) : accInScopeNFB acc = true := by
  have h1 := accInScopeNFB'_of_readOrFetch h
  unfold accInScopeNFB' at h1
  unfold accInScopeNFB
  simp only [Bool.and_eq_true] at h1 ⊢
  exact h1

private theorem if_or_rw_of_readOrFetch {acc : AccessDescriptor}
    (h : accReadOrFetchNFB acc = true) :
    acc.acctype = .AccessType_IFETCH ∨ acc.read = true ∨ acc.write = true := by
  simp only [accReadOrFetchNFB, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with (h1 | h2) | h3
  · cases ha : acc.acctype <;> rw [ha] at h1 <;> first | exact Or.inl rfl | cases h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- `Orig OEL0 OEL0` for `AArch64_MemSingle_read__1` covering IFETCH, SVE FF/NF, and all EL0 data reads. -/
theorem orig_memSingle_read_all (hNF : SupplySveNfTranslate) (deps : MemSingleReadDeps)
    (origReadGIC : ∀ off, Orig OEL0 OEL0 (__ReadGIC off))
    (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool)
    (hacc : accReadOrFetchNFB accdesc_in = true) :
    Orig OEL0 OEL0 (AArch64_MemSingle_read__1 address size accdesc_in aligned ispair) := by
  have haccNF := accInScopeNFB_of_readOrFetch hacc
  have hif_or_rw := if_or_rw_of_readOrFetch hacc
  have hmr_phys : ∀ d sz a, MemReify (PhysMemRead d sz a none) := fun d sz a =>
    (SSDirect.ArmFull.Functions.PhysMemRead d sz a none).1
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
  have hmr_er : ∀ st d sz a, MemReify (HandleExternalReadAbort st d sz a) := fun st d sz a => (deps.origExtRead st d sz a).1
  have hmr_tc := deps.mrTagChecked
  have hmr_ft := deps.mrFailTx
  have hmr_ct := deps.mrCheckTag
  have hmr_tf := deps.mrTagFault
  have hmr_sp := deps.mrSpeLS
  have hmr_tx := deps.mrMemHasTx
  unfold AArch64_MemSingle_read__1
  refine orig_assert_bind _ _ _ ?_ (fun hsz_b => ?_); · mr_auto
  have hsz := size_cases_of_assert_all size hsz_b
  refine orig_bind OEL0 _ _ (mapG origClosedE _ _ (orig_bind OEL0 _ _ (orig_occ _ ors_EE) (fun l => deps.origUndefBV l _))) (fun vn => ?_)
  refine orig_bind OEL0 _ _ deps.origHaveLSE2 (fun w0 => ?_)
  suffices hpost : address.toNat % 4096 + size ≤ 4096 → _ by
    refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · refine bind_assoc_orig_all _ _ _ ?_
      unfold AllInAlignedQuantity
      refine bind_assoc_orig_all _ _ _ ?_
      refine orig_assert_bind _ _ _ ?_ (fun _ => ?_); · mr_auto
      refine bind_pure_orig_all _ _ ?_
      refine orig_assert_bind _ _ _ ?_ (fun hal => hpost (page_bound_of_allInAligned16 address size hsz hal)); mr_auto
    · refine orig_assert_bind _ _ _ ?_ (fun hal => hpost (page_bound_of_isAligned address size hsz hal)); mr_auto
  intro hpage
  refine orig_haveMTE2_and_bind accdesc_in.tagchecked _ (oimp_refl OEL0) ?_ ?_; · intro _; mr_auto
  simp only [Bool.false_eq_true, ite_false]
  refine bind_pure_orig_all _ _ ?_
  refine orig_translateAddress_nf_bind hNF address accdesc_in aligned size haccNF _ ?_ ?_; · intro _; mr_auto
  intro hs memaddrdesc hpf
  by_cases hflt : IsFault memaddrdesc = true
  · rw [ite_eq_left hflt]
    exact orig_bind OFF _ _ (oel0At_of_oel0_off (deps.origAbort _ _)) (fun _ =>
      ⟨by mr_auto, fun _ _ _ h => h.elim⟩)
  · have hnf : IsFault memaddrdesc = false := Bool.eq_false_iff.mpr hflt
    rw [ite_eq_right hflt]
    obtain ⟨hpa_mod, hpage_ok⟩ := hpf hnf
    have hpa_lt : memaddrdesc.paddress.address.toNat + size ≤ 2 ^ 56 := by
      have := memaddrdesc.paddress.address.isLt
      omega
    have hbytes : accdesc_in.acctype ≠ .AccessType_IFETCH →
        ∀ a, memaddrdesc.paddress.address.toNat ≤ a →
          a < memaddrdesc.paddress.address.toNat + size → IsEl0ReadByte hs a := by
      intro hdata a hlo hhi
      have hrw : accdesc_in.read = true ∨ accdesc_in.write = true := by
        rcases hif_or_rw with h | h
        · exact (hdata h).elim
        · exact h
      have hi : address.toNat % 4096 + (a - memaddrdesc.paddress.address.toNat) < 4096 := by omega
      have h1 := (hpage_ok hdata hrw (a - memaddrdesc.paddress.address.toNat) hi).1
      rwa [Nat.add_sub_cancel' hlo] at h1
    refine orig_haveTME_bind _ oel0At_to_oel0 ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    refine orig_haveMTE2_and_bind accdesc_in.tagchecked _ oel0At_to_oel0 ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    refine orig_readIdle_bind _ (fun _ _ _ h => oel0_idle h.2) ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBool l))) (fun atomic0 => ?_)
    refine orig_bind (OEL0At hs) _ _ (orig_ite _ _ _ (fun _ => orig_pure _ (ors_at hs)) (fun _ =>
      orig_ite _ _ _ (fun _ =>
        orig_bind (OEL0At hs) _ _ (orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origCU _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))) (fun _ =>
        orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origAlignFault _)) (fun _ => orig_bind OFF _ _ (oel0At_of_oel0_off (deps.origAbort _ _)) (fun _ => orig_pure _ (fun _ _ _ _ h _ => h.elim)))) (fun _ => orig_pure _ (ors_at hs))))
      (fun _ => orig_ite _ _ _ (fun _ => orig_pure _ (ors_at hs)) (fun _ => oel0At_of_oel0 (deps.origImpdef _))))) (fun atomic => ?_)
    refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefStatus l))) (fun memstatus0 => ?_)
    refine orig_weaken _ ?_ (oimp_refl (OEL0At hs)) (oel0At_to_oel0 (hs := hs))
    refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_physMemRead_at_or_ifetch origReadGIC memaddrdesc size accdesc_in none hs hbytes)) (fun w16 => ?_)
      refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))
    · refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
      · refine orig_assert_bind _ _ _ ?_ (fun hsz816 => ?_); · mr_auto
        have hhalf : Sail.Int.toNatChecked (Int.ediv size 2) = size / 2 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hsz816
          rcases hsz816 with rfl | rfl <;> decide
        have hhalf_pos : size = 8 ∨ size = 16 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hsz816; exact hsz816
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBV l _)))) (fun _ => ?_)
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBV l _)))) (fun _ => ?_)
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_physMemRead_at_or_ifetch origReadGIC memaddrdesc _ accdesc_in none hs (fun hd a hlo hhi => hbytes hd a hlo (by omega)))) (fun _ => ?_)
        refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => ?_)) (fun _ => ?_)
        all_goals
          refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_physMemRead_at_or_ifetch origReadGIC _ _ accdesc_in none hs (fun hd a hlo hhi => ?_))) (fun _ => ?_)
          · dsimp only at hlo hhi
            rw [show (BitVec.addInt memaddrdesc.paddress.address (Sail.Int.toNatChecked (Int.ediv size 2) : Int)).toNat = memaddrdesc.paddress.address.toNat + size / 2 by rw [hhalf]; exact addInt_toNat_eq_all memaddrdesc.paddress.address (size / 2) (by omega)] at hlo hhi
            exact hbytes hd a (by omega) (by omega)
          · refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))
      · refine orig_bind (OEL0At hs) _ _ ?_ (fun _ => orig_pure _ (ors_at hs))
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
          simp only [Membership.mem] at hi; have hhi := hi.1.2; rw [hup] at hhi; omega
        have hpa_cur1 : lv.1.paddress.address.toNat = memaddrdesc.paddress.address.toNat + i.toNat := hpa_cur (by omega)
        have hbyte : accdesc_in.acctype ≠ .AccessType_IFETCH →
            ∀ a, lv.1.paddress.address.toNat ≤ a →
              a < lv.1.paddress.address.toNat + 1 → IsEl0ReadByte hs a := fun hd a hlo hhi =>
          hbytes hd a (by omega) (by omega)
        refine ⟨?_, fun s m u hu hside r t ht => ?_⟩
        · refine orig_bind (OEL0At hs) _ _ (orig_physMemRead_at_or_ifetch origReadGIC lv.1 1 accdesc_in none hs hbyte) (fun w20 => ?_)
          refine orig_ite (IsFault__2 w20.1 = true) _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))
        obtain ⟨w20, v1, _, ht⟩ := ok_bind ht
        by_cases hf2 : IsFault__2 w20.1 = true
        · simp only [hf2, ite_true] at ht
          obtain ⟨_, v2, _, ht⟩ := ok_bind ht
          cases ht
          dsimp only at *; refine ⟨by omega, by omega, fun hnext => ?_⟩
          rw [addInt1_toNat_eq_all _ (by omega), hpa_cur1]; omega
        · simp only [hf2, ite_false] at ht
          cases ht
          dsimp only at *; refine ⟨by omega, by omega, fun hnext => ?_⟩
          rw [addInt1_toNat_eq_all _ (by omega), hpa_cur1]; omega

/-! ## 2. `MemNF_read` (SVE LDNF1/LDFF1 wrapper around `MemSingleNF_read`) -/

private theorem memSingleNFDeps_inst (hSup : OriginsSupply) : MemSingleNFDeps where
  origUndefBV l n := by unfold undefined_bitvector_at; exact orig_chooseAt _ l ors_EE
  origUndefStatus l := ofS hSup (Gen.ArmFull.Functions.undefined_PhysMemRetStatus l ())
  origNoFault acc := ofS hSup (Gen.ArmFull.Functions.NoFault__1 acc)
  origCU u := ofS hSup (Gen.ArmFull.Functions.ConstrainUnpredictableBool u)
  origUnkBits n := ofS hSup (Gen.ArmFull.Functions.__UNKNOWN_bits n)
  origIsExtSync st w d sz acc := ofS hSup (Gen.ArmFull.Functions.IsExternalAbortTakenSynchronously st w d sz acc)
  mrTagChecked va acc := (RLDirect.ArmFull.Functions.AArch64_AccessIsTagChecked va acc).1
  mrCheckTag d acc pt := (RLDirect.ArmFull.Functions.AArch64_CheckTag d acc pt).1

private theorem orig_assert_bindE' {ε α : Type} (c : Bool) (msg : String)
    (f : Unit → SailME ε α) (hf : c = true → Orig OEL0 OEL0 (ExceptT.run (f ()))) :
    Orig OEL0 OEL0 (ExceptT.run (ArmFull.assert c msg >>= f)) := by
  cases c
  · show Orig OEL0 OEL0 (EStateM.throw (Error.Assertion msg))
    exact orig_throw _
  · exact hf rfl

private theorem orig_memSingleNF_read_any (hSup : OriginsSupply) (address : BitVec 64) (size : Nat)
    (accdesc : AccessDescriptor) (aligned : Bool)
    (hacc : accReadOrFetchNFB accdesc = true)
    (hpage : address.toNat % 4096 + size ≤ 4096) :
    Orig OEL0 OEL0 (MemSingleNF_read address size accdesc aligned) := by
  by_cases hif : accdesc.acctype = .AccessType_IFETCH
  · unfold MemSingleNF_read
    refine runSME origClosedE _ ?_
    refine orig_assert_bindE' _ _ _ (fun hsve => ?_)
    rw [hif] at hsve; cases hsve
  · have haccNF := accInScopeNFB_of_readOrFetch hacc
    have hrw : accdesc.read = true ∨ accdesc.write = true := by
      rcases if_or_rw_of_readOrFetch hacc with h | h
      · exact (hif h).elim
      · exact h
    exact orig_memSingleNF_read hSup.2.1 (memSingleNFDeps_inst hSup) address size accdesc aligned haccNF hrw hpage

private theorem forInIntE_orig {ε β : Type} (r : IntRange) (b0 : β)
    (f : (i : Int) → i ∈ r → β → SailME ε (ForInStep β))
    (hf : ∀ i h b, Orig OEL0 OEL0 (ExceptT.run (f i h b))) :
    Orig OEL0 OEL0 (ExceptT.run (IntRange.forIn' r b0 f)) := by
  unfold IntRange.forIn'
  have key : ∀ (n : Nat) (b : β) (i : Int) (hs : (i - r.start) % r.step = 0),
      (if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat) ≤ n →
      Orig OEL0 OEL0 (ExceptT.run (IntRange.forIn'.loop r f b i hs)) := by
    intro n
    induction n with
    | zero =>
      intro b i hs hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem; exfalso; simp only [Membership.mem] at hmem
        split at hn <;> simp_all <;> omega
      · exact orig_pure _ ors_EE
    | succ n ih =>
      intro b i hs hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem
        refine bindE origClosedE _ _ (hf i hmem b) (fun step => ?_)
        cases step with
        | done b' => exact pureE origClosedE _
        | yield b' =>
          apply ih
          have := r.step_pos; simp only [Membership.mem] at hmem
          split at hn <;> split <;> simp_all <;> omega
      · exact orig_pure _ ors_EE
  exact key _ b0 r.start (by simp) (Nat.le_refl _)

theorem orig_memNF_read (hSup : OriginsSupply) (address : BitVec 64) (size : Nat) (accdesc : AccessDescriptor)
    (hacc : accReadOrFetchNFB accdesc = true) :
    Orig OEL0 OEL0 (MemNF_read address size accdesc) := by
  unfold MemNF_read
  refine runSME origClosedE _ ?_
  refine bindE origClosedE _ _ (bindE origClosedE _ _ (liftE origClosedE _ (orig_occ _ ors_EE)) (fun l => liftE origClosedE _ (ofS hSup (Gen.ArmFull.Functions.undefined_Constraint l ())))) (fun _ => ?_)
  refine orig_assert_bindE' _ _ _ (fun hsz_b => ?_)
  have hsz := size_cases_of_assert_all size hsz_b
  refine bindE origClosedE _ _ (bindE origClosedE _ _ (liftE origClosedE _ (orig_occ _ ors_EE)) (fun l => mapE origClosedE _ _ (liftE origClosedE _ (by unfold undefined_bitvector_at; exact orig_chooseAt _ l ors_EE)))) (fun vn => ?_)
  refine bindE origClosedE _ _ (bindE origClosedE _ _ (liftE origClosedE _ (orig_occ _ ors_EE)) (fun l => liftE origClosedE _ (by unfold undefined_bool_at; exact orig_chooseAt _ l ors_EE))) (fun bad0 => ?_)
  refine bindE origClosedE _ _ (iteE origClosedE _ _ _ (liftE origClosedE _ (ofS hSup (Gen.ArmFull.Functions.AlignmentEnforced ()))) (pureE origClosedE _)) (fun w1 => ?_)
  refine iteE origClosedE _ _ _
    (bindE origClosedE _ _ (mapE origClosedE _ _ (liftE origClosedE _ (ofS hSup (Gen.ArmFull.Functions.__UNKNOWN_bits _)))) (fun _ => pureE origClosedE _)) ?_
  refine bindE origClosedE _ _ ?_ (fun _ => bindE origClosedE _ _ (liftE origClosedE _ (ofS hSup (Gen.ArmFull.Functions.BigEndian _))) (fun _ => pureE origClosedE _))
  by_cases hat : (!(IsAligned__1 address size || (size == 1))) = true
  · rw [ite_eq_left hat]
    refine bindE origClosedE _ _ (liftE origClosedE _ (orig_memSingleNF_read_any hSup address 1 accdesc _ hacc (by omega))) (fun w3 => ?_)
    refine iteE origClosedE _ _ _
      (bindE origClosedE _ _ (mapE origClosedE _ _ (liftE origClosedE _ (ofS hSup (Gen.ArmFull.Functions.__UNKNOWN_bits _)))) (fun w4 =>
        bindE origClosedE _ _ (throwSME origClosedE _) (fun _ => pureE origClosedE _))) ?_
    refine bindE origClosedE _ _ (iteE origClosedE _ _ _
      (bindE origClosedE _ _ (liftE origClosedE _ (ofS hSup (Gen.ArmFull.Functions.ConstrainUnpredictable _))) (fun c =>
        orig_assert_bindE' _ _ _ (fun _ => pureE origClosedE _)))
      (pureE origClosedE _)) (fun al2 => ?_)
    refine bindE origClosedE _ _ ?_ (fun _ => pureE origClosedE _)
    refine bindE origClosedE _ _ (forInIntE_orig _ _ _ (fun i _ st => ?_)) (fun _ => pureE origClosedE _)
    refine bindE origClosedE _ _ (liftE origClosedE _ (orig_memSingleNF_read_any hSup (BitVec.addInt address i) 1 accdesc al2 hacc (by omega))) (fun w5 => ?_)
    refine iteE origClosedE _ _ _
      (bindE origClosedE _ _ (bindE origClosedE _ _ (mapE origClosedE _ _ (liftE origClosedE _ (ofS hSup (Gen.ArmFull.Functions.__UNKNOWN_bits _)))) (fun _ => throwSME origClosedE _)) (fun _ => pureE origClosedE _))
      (pureE origClosedE _)
  · rw [ite_eq_right hat]
    have hpage : address.toNat % 4096 + size ≤ 4096 := by
      have hor : (IsAligned__1 address size || (size == 1)) = true := by
        cases h : (IsAligned__1 address size || (size == 1))
        · simp [h] at hat
        · rfl
      simp only [Bool.or_eq_true, beq_iff_eq] at hor
      rcases hor with hal | h1
      · exact page_bound_of_isAligned address size hsz hal
      · subst h1; omega
    refine bindE origClosedE _ _ (mapE origClosedE _ _ (liftE origClosedE _ (orig_memSingleNF_read_any hSup address size accdesc _ hacc hpage))) (fun w7 => ?_)
    refine iteE origClosedE _ _ _
      (bindE origClosedE _ _ (bindE origClosedE _ _ (mapE origClosedE _ _ (liftE origClosedE _ (ofS hSup (Gen.ArmFull.Functions.__UNKNOWN_bits _)))) (fun _ => throwSME origClosedE _)) (fun _ => pureE origClosedE _))
      (pureE origClosedE _)

/-! ## 3. `AArch64_TagMemZero`, `AArch64_DataMemZero`, and `AArch64_MemZero` (ALL `cachetype`, ZERO `noMTE`!) -/

/-- `accDcTagB`: EL0 non-secure plain DC/IC/DCZero descriptor with arbitrary `tagaccess`. -/
def accDcTagB (acc : AccessDescriptor) : Bool :=
  (acc.el == EL0) && (acc.ss == SecurityState.SS_NonSecure) &&
  !acc.read &&
  (((acc.acctype == .AccessType_DC) && !acc.write) ||
   ((acc.acctype == .AccessType_IC) && !acc.write) ||
   ((acc.acctype == .AccessType_DCZero) && acc.write)) &&
  !acc.transactional && !acc.nonfault && !acc.firstfault &&
  !acc.ls64 && !acc.a32lsmd

private theorem ss_eq_of_beq_all {a : SecurityState} (h : (a == SecurityState.SS_NonSecure) = true) :
    a = SecurityState.SS_NonSecure := by
  cases a <;> first | rfl | cases h

private theorem acctype_eq_of_beq_all {a b : AccessType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem dcKindTag_of_b {acc : AccessDescriptor} (h : accDcTagB acc = true) :
    acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ SupplyDcKind acc ∧
    (acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.a32lsmd = false) := by
  simp only [accDcTagB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨beq_iff_eq.mp h1, ss_eq_of_beq_all h2, ⟨h3, ?_⟩, h5, h6, h7, h8, h9⟩
  rcases h4 with (⟨ht, hw⟩ | ⟨ht, hw⟩) | ⟨ht, hw⟩
  · exact Or.inl ⟨acctype_eq_of_beq_all ht, hw⟩
  · exact Or.inr (Or.inl ⟨acctype_eq_of_beq_all ht, hw⟩)
  · exact Or.inr (Or.inr ⟨acctype_eq_of_beq_all ht, hw⟩)

private theorem dcScopeTag_of_oel0 {s u : State} {m_ref : Mem} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg}
    (ho : OEL0 s m_ref u)
    (hcfg : cfgAt s va = some c)
    (hacc : accDcTagB acc = true) :
    SupplyDcScopeTag { u with mem := m_ref } va acc c := by
  obtain ⟨hctrl, hdis, hregs, hinv⟩ := ho
  obtain ⟨hel, hns, hkind, hplain⟩ := dcKindTag_of_b hacc
  let acc0 : AccessDescriptor := { acc with tagaccess := false }
  have hkind0 : SupplyDcKind acc0 := hkind
  have hplain0 : acc0.transactional = false ∧ acc0.nonfault = false ∧ acc0.firstfault = false ∧
      acc0.ls64 = false ∧ acc0.tagaccess = false ∧ acc0.a32lsmd = false :=
    ⟨hplain.1, hplain.2.1, hplain.2.2.1, hplain.2.2.2.1, rfl, hplain.2.2.2.2⟩
  have hDc0 := dcScope_of_oel0 (acc := acc0) ⟨hctrl, hdis, hregs, hinv⟩ hcfg hel hns hkind0 hplain0
  exact {
    cfg := hDc0.cfg, el0 := hel, nonsecure := hns, kind := hkind, plain := hplain,
    s1on := hDc0.s1on, execEL0 := hDc0.execEL0, aarch64 := hDc0.aarch64,
    aa64el0 := hDc0.aa64el0, noA32 := hDc0.noA32, curSS := hDc0.curSS,
    noSPE := hDc0.noSPE, debugQuiet := hDc0.debugQuiet, descMem := hDc0.descMem
  }

/-- `IsDebugException` is pure (`Orig OTT OTT`). -/
private theorem orig_isDebug_ott (f : FaultRecord) : Orig OTT OTT (IsDebugException f) := by
  unfold IsDebugException
  refine orig_assert_bind _ _ _ (by mr_auto) (fun _ => orig_pure _ ors_TT)

private theorem memAccesses_memRead_mem_all {pa n : Nat} {va : Option Nat}
    {kd : Access_kind Arch.arch_ak} {tag : Bool} {evs : List Sail.ConcurrencyInterfaceV1.Event}
    (he : Sail.ConcurrencyInterfaceV1.Event.memRead pa n va kd tag ∈ evs) :
    (false, pa, n) ∈ memAccesses evs := by
  unfold memAccesses; rw [List.mem_filterMap]; exact ⟨Sail.ConcurrencyInterfaceV1.Event.memRead pa n va kd tag, he, rfl⟩

private theorem memAccesses_memWrite_mem_all {pa n : Nat} {va : Option Nat}
    {kd : Access_kind Arch.arch_ak} {v : Option (BitVec (8 * n))} {tag : Option Bool} {evs : List Sail.ConcurrencyInterfaceV1.Event}
    (he : Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va kd v tag ∈ evs) :
    (true, pa, n) ∈ memAccesses evs := by
  unfold memAccesses; rw [List.mem_filterMap]; exact ⟨Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va kd v tag, he, rfl⟩

/-- Side-sync + origin properties for `AArch64_TranslateAddress` on `DcScopeTag` (arbitrary `tagaccess`, ZERO `noMTE`). -/
private theorem translateAddress_dcTag_side_origins (hDC : SupplyDcTagTranslate)
    {s u : State} {m_ref : Mem} {va : BitVec 64} {acc : AccessDescriptor}
    {size : Int} {c : Cfg}
    (hDc : SupplyDcScopeTag { u with mem := m_ref } va acc c)
    (hside : Side armCls u.mem m_ref (newEvents u (AArch64_TranslateAddress va acc true size u))) :
    ∃ (ad : AddressDescriptor) (t_ref : State) (o : Translate.Outcome) (up : Option LeafUpdate),
      AArch64_TranslateAddress va acc true size { u with mem := m_ref } = .ok ad t_ref ∧
      AArch64_TranslateAddress va acc true size u =
        withMem (replayWrites
          (newEvents { u with mem := m_ref }
            (AArch64_TranslateAddress va acc true size { u with mem := m_ref })) u.mem)
          (.ok ad t_ref) ∧
      newEvents u (AArch64_TranslateAddress va acc true size u) =
        newEvents { u with mem := m_ref }
          (AArch64_TranslateAddress va acc true size { u with mem := m_ref }) ∧
      t_ref.mem = replayWrites
        (newEvents u (AArch64_TranslateAddress va acc true size u)) m_ref ∧
      Agrees { u with mem := m_ref } va acc c o ad ∧
      t_ref.regs = u.regs ∧
      t_ref.mem = applyUpdate c.ee m_ref up ∧
      SupplyDcTagEvidence c (memOf { u with mem := m_ref }) acc va o up ∧
      ClsTouchesEl0 s (newEvents u (AArch64_TranslateAddress va acc true size u)) ∧
      TTWWritesInWalk { u with mem := m_ref }
        (newEvents u (AArch64_TranslateAddress va acc true size u)) := by
  let u_ref : State := { u with mem := m_ref }
  obtain ⟨ad, t_ref, hrun_ref, o, up, evs, hAg, hregs_ref, hmem_ref, hev_ref, hmemEv, hEv, hlu⟩ :=
    hDC u_ref va acc size c hDc
  have hnev_ref : newEvents u_ref (AArch64_TranslateAddress va acc true size u_ref) = evs := by
    rw [hrun_ref]; exact newEvents_of hev_ref
  have hug : ∀ e ∈ evs, unclsOrGICb e = true := by
    obtain ⟨d, hed, _, hd⟩ := translateAddress_unclsOrGIC va acc true size u_ref
    have hdeq : d = evs := by rw [← hnev_ref]; exact (newEvents_of hed).symm
    rw [← hdeq]; exact hd
  have hnoGIC_read : ∀ pa n va' kd tag, Event.memRead pa n va' kd tag ∈ evs → pa >>> 16 ≠ GIC_BASE.toNat := by
    intro pa n va' kd tag he
    have hmem := memAccesses_memRead_mem_all he
    rw [hmemEv] at hmem; unfold accessesOf at hmem; rw [List.mem_append] at hmem
    rcases hmem with hwalk | hupd
    · rw [List.mem_map] at hwalk; obtain ⟨a, ha, heq⟩ := hwalk
      simp only [Prod.mk.injEq] at heq; rw [← heq.2.1]; exact (hDc.descMem a ha 0 (by decide)).2.1
    · cases up with
      | none => simp at hupd
      | some lu =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd
        rcases hupd with ⟨_, rfl, _⟩ | ⟨hf, _, _⟩
        · exact (hDc.descMem lu.addr (hlu lu rfl) 0 (by decide)).2.1
        · cases hf
  have hnoGIC_write : ∀ pa n va' kd v tag, Event.memWrite pa n va' kd v tag ∈ evs → pa >>> 16 ≠ GIC_BASE.toNat := by
    intro pa n va' kd v tag he
    have hmem := memAccesses_memWrite_mem_all he
    rw [hmemEv] at hmem; unfold accessesOf at hmem; rw [List.mem_append] at hmem
    rcases hmem with hwalk | hupd
    · rw [List.mem_map] at hwalk; obtain ⟨_, _, heq⟩ := hwalk
      simp only [Prod.mk.injEq] at heq; cases heq.1
    · cases up with
      | none => simp at hupd
      | some lu =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd
        rcases hupd with ⟨hf, _, _⟩ | ⟨_, rfl, _⟩
        · cases hf
        · exact (hDc.descMem lu.addr (hlu lu rfl) 0 (by decide)).2.1
  have huncls : UnclassifiedReads (newEvents u_ref (AArch64_TranslateAddress va acc true size u_ref)) := by
    rw [hnev_ref]
    intro pa n va' kd tag he
    have h1 := hug _ he; have hng := hnoGIC_read pa n va' kd tag he
    simp [unclsOrGICb, hng] at h1; simp [h1]
  have hcls : ClsTouchesEl0 s evs := by
    intro e he a ht
    cases e with
    | memRead pa n va' kd tag =>
      have h1 := hug _ he; have hng := hnoGIC_read pa n va' kd tag he
      simp [unclsOrGICb, hng] at h1; simp [Touches, h1] at ht
    | memWrite pa n va' kd v tag =>
      have h1 := hug _ he; have hng := hnoGIC_write pa n va' kd v tag he
      simp [unclsOrGICb, hng] at h1; simp [Touches, h1] at ht
    | _ => simp [Touches] at ht
  have httw : TTWWritesInWalk u_ref evs := by
    intro e he
    cases e with
    | memWrite pa n va' kd v tag =>
      cases kd with
      | AK_ttw _ =>
        cases v with
        | none => trivial
        | some val =>
          intro a hlo hhi
          have hmem := memAccesses_memWrite_mem_all he
          rw [hmemEv] at hmem; unfold accessesOf at hmem; rw [List.mem_append] at hmem
          rcases hmem with hwalk | hupd
          · rw [List.mem_map] at hwalk; obtain ⟨_, _, heq⟩ := hwalk
            simp only [Prod.mk.injEq] at heq; cases heq.1
          · cases up with
            | none => simp at hupd
            | some lu =>
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd
              rcases hupd with ⟨hf, _, _⟩ | ⟨_, rfl, rfl⟩
              · cases hf
              · have hreads := (hlu lu rfl)
                have hreq : (translate c (memOf u_ref) (accessOf acc true) va).reads =
                    (translate c (memOf u_ref) ⟨false, true, false, true⟩ va).reads := by
                  unfold translate
                  have hvo : c.vaOutOfRange (accessOf acc true) va =
                      c.vaOutOfRange ⟨false, true, false, true⟩ va := by
                    unfold Cfg.vaOutOfRange Cfg.addrTop accessOf
                    rcases hDc.kind.2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> rfl
                  rw [hvo]; split
                  · rfl
                  · generalize c.walkFrom (memOf u_ref) va 4 c.startLevel c.tableBase0 {} = w
                    rcases w with ⟨reads, res⟩; cases res <;> rfl
                rw [hreq] at hreads
                exact ⟨va, c, lu.addr, hDc.cfg, hreads, hlo, hhi⟩
      | _ => trivial
    | _ => trivial
  have hss := (translateAddress_sideSync va acc true size).2 u_ref u.mem
  have hu_eq : ({ u_ref with mem := u.mem } : State) = u := by cases u; rfl
  rw [hu_eq] at hss
  have hsync0 := hss hside huncls
  have hsync : AArch64_TranslateAddress va acc true size u =
      withMem (replayWrites (newEvents u_ref (AArch64_TranslateAddress va acc true size u_ref)) u.mem)
        (.ok ad t_ref) := by
    calc AArch64_TranslateAddress va acc true size u
        = withMem (replayWrites (newEvents u_ref (AArch64_TranslateAddress va acc true size u_ref)) u.mem)
            (AArch64_TranslateAddress va acc true size u_ref) := hsync0
      _ = _ := by rw [hrun_ref]
  have hnev_eq : newEvents u (AArch64_TranslateAddress va acc true size u) =
      newEvents u_ref (AArch64_TranslateAddress va acc true size u_ref) := by
    simp [newEvents, finSt, withMem, hsync, hrun_ref, u_ref]
  obtain ⟨d, hed, hmd⟩ := (translateAddress_sideSync va acc true size).1 u_ref
  rw [hrun_ref] at hed hmd; dsimp only [finSt] at hed hmd
  have hnd : newEvents u_ref (AArch64_TranslateAddress va acc true size u_ref) = d := by
    rw [hrun_ref]; exact newEvents_of hed
  refine ⟨ad, t_ref, o, up, hrun_ref, hsync, hnev_eq, by rw [hnev_eq, hnd]; exact hmd,
    hAg, hregs_ref, hmem_ref, hEv, by rw [hnev_eq, hnev_ref]; exact hcls,
    by rw [hnev_eq, hnev_ref]; exact httw⟩

/-- Bind `AArch64_TranslateAddress` on `accDcTagB` (arbitrary `tagaccess`, ZERO `noMTE`). -/
theorem orig_translateAddress_dcTag_bind (hDC : SupplyDcTagTranslate) {B : OPred} {β : Type}
    (va : BitVec 64) (acc : AccessDescriptor) (size : Int)
    (hacc : accDcTagB acc = true) (hzero : acc.acctype = .AccessType_DCZero)
    (k : AddressDescriptor → M β)
    (hmrk : ∀ ad, MemReify (k ad))
    (hk_flt : ∀ ad, IsFault ad = true → Orig OTT B (k ad))
    (hk_ok : ∀ (s : State) (ad : AddressDescriptor),
      IsFault ad = false →
      ad.paddress.address.toNat % 4096 = va.toNat % 4096 →
      (∀ i, va.toNat % 4096 + i < 4096 →
        IsEl0ReadByte s (ad.paddress.address.toNat + i) ∧
        OkWritePage s (ad.paddress.address.toNat + i)) →
      Orig (OEL0At s) B (k ad)) :
    Orig OEL0 B (AArch64_TranslateAddress va acc true size >>= k) := by
  obtain ⟨_, _, hkind, _⟩ := dcKindTag_of_b hacc
  have hmrp := (translateAddress_sideSync va acc true size).1
  refine ⟨mr_bind _ k hmrp hmrk, fun s m_ref u hu hside => ?_⟩
  obtain ⟨hctrl, hdis, hregs, hinv⟩ := hu
  obtain ⟨c, hc⟩ := hctrl.cfgAll va
  have hDc := dcScopeTag_of_oel0 ⟨hctrl, hdis, hregs, hinv⟩ hc hacc
  obtain ⟨dp, hep, hmp⟩ := hmrp u
  have hnp : newEvents u (AArch64_TranslateAddress va acc true size u) = dp := newEvents_of hep
  have hside1 : Side armCls u.mem m_ref (newEvents u (AArch64_TranslateAddress va acc true size u)) := by
    cases hp : AArch64_TranslateAddress va acc true size u with
    | error e t =>
      have hbind0 : (AArch64_TranslateAddress va acc true size >>= k) u = .error e t := by
        simp [Bind.bind, EStateM.bind, hp]
      rw [hbind0] at hside; exact hside
    | ok ad t =>
      have hbind0 : (AArch64_TranslateAddress va acc true size >>= k) u = k ad t := by
        simp [Bind.bind, EStateM.bind, hp]
      rw [hbind0] at hside
      rw [hp] at hep hmp; dsimp only [finSt] at hep hmp
      obtain ⟨df, hef, _⟩ := hmrk ad t
      have htot : (finSt (k ad t)).events.toList = u.events.toList ++ (dp ++ df) := by
        rw [hef, hep, List.append_assoc]
      rw [newEvents_of htot, side_append] at hside
      rw [← hp, hnp]; exact hside.1
  obtain ⟨ad, t_ref, o, up, hrun_ref, hsync, hnev_eq, hm_replay, hAg, hregs_ref, hm_upd, hEv, hcls_p, httw_p⟩ :=
    translateAddress_dcTag_side_origins hDC (s := s) hDc hside1
  let t : State := { t_ref with mem := replayWrites (newEvents { u with mem := m_ref } (AArch64_TranslateAddress va acc true size { u with mem := m_ref })) u.mem }
  have hpu : AArch64_TranslateAddress va acc true size u = .ok ad t := by rw [hsync]; rfl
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
  have hcfg_same : ∀ x, cfgAt { u with mem := m_ref } x = cfgAt s x :=
    hctrl.cfgSame { u with mem := m_ref } hregs
  have hregs' : OriginRegsEq s.regs t.regs := originRegsEq_of_regs hregs_ref hregs
  have hside_k : Side armCls t.mem (replayWrites dp m_ref) (newEvents t (k ad t)) := by
    rw [hnf, hmp]; exact hside.2
  have httw_s : TTWWritesInWalk s dp := by
    rw [← hnp]; exact ttwWritesInWalk_of_takenMem hinv hcfg_same httw_p
  have hcls_s : ClsTouchesEl0 s dp := by rw [← hnp]; exact hcls_p
  have ht_idle : OTT s (replayWrites dp m_ref) t := by
    show Register.SPESampleInFlight.get t.regs = false
    have : t.regs = u.regs := hregs_ref
    rw [this]; exact oel0_idle ⟨hctrl, hdis, hregs, hinv⟩
  by_cases hflt : IsFault ad = true
  · have h2 := (hk_flt ad hflt).2 s (replayWrites dp m_ref) t ht_idle hside_k
    refine ⟨⟨?_, ?_⟩, ?_, fun _ => h2.2.2 ht_idle⟩
    · rw [hntot]; exact clsTouchesEl0_append hcls_s (by rw [← hnf]; exact h2.1.1)
    · rw [hntot]; exact ttwWritesInWalk_append httw_s (by rw [← hnf]; exact h2.1.2)
    · intro b v hv; rw [hntot, replayWrites_append, ← hnf]; exact h2.2.1 b v hv
  · have hnfault : IsFault ad = false := Bool.eq_false_iff.mpr hflt
    have hag := hAg.2
    cases o with
    | fault k' lv =>
      unfold IsFault at hnfault; rw [hag.1] at hnfault
      cases k' <;> exact absurd hnfault (by decide)
    | ok pa attrs nG gp =>
      obtain ⟨alt, halt, hout, hup_eq⟩ := hEv.1 hzero pa attrs nG gp rfl
      have hinv' : TakenMem s (replayWrites dp m_ref) := by
        rw [← hnp, ← hm_replay, hm_upd, ← hup_eq]
        exact takenMem_applyUpdate hinv hc halt (fun x c' hc' => hctrl.cfgUniform x va c' c hc' hc)
      have hpa : ad.paddress.address.toNat = pa := hag.2.1
      have hmod : ad.paddress.address.toNat % 4096 = va.toNat % 4096 := by
        rw [hpa]; exact ok_pa_mod4096 halt hout
      have hbytes : ∀ i, va.toNat % 4096 + i < 4096 →
          IsEl0ReadByte s (ad.paddress.address.toNat + i) ∧
          OkWritePage s (ad.paddress.address.toNat + i) := by
        intro i hi; rw [hpa]
        have hbounds := hctrl.cfgBounds va c hc
        have hcfg_same_sm : ∀ x, cfgAt { s with mem := m_ref } x = cfgAt s x :=
          hctrl.cfgSame { s with mem := m_ref } (originRegsEq_refl s.regs)
        have hcfg_sm : cfgAt { s with mem := m_ref } va = some c := by rw [hcfg_same_sm va]; exact hc
        have hfetch : (accessOf acc true).fetch = false := by unfold accessOf; rw [hzero]; rfl
        have hrw : (accessOf acc true).read = true ∨ (accessOf acc true).write = true := by
          unfold accessOf
          rcases hkind.2 with ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, hw⟩
          · rw [hzero] at he; cases he
          · rw [hzero] at he; cases he
          · exact Or.inr hw
        have halt_sm : alt ∈ (translate c (memOf { s with mem := m_ref }) (accessOf acc true) va).alts := halt
        have hcfg_sm_i : cfgAt { s with mem := m_ref } (BitVec.ofNat 64 (va.toNat + i)) = some c := by
          rw [hcfg_same_sm, hctrl.cfgPage va i hi]; exact hc
        have hdata_sm : IsEl0DataByte { s with mem := m_ref } (pa + i) :=
          isEl0DataByte_same_page (u := { s with mem := m_ref }) hcfg_sm_i hfetch hrw halt_sm hout hi hbounds.1 hbounds.2
        have hread_s : IsEl0ReadByte s (pa + i) :=
          isEl0ReadByte_before hinv hcfg_same_sm (isEl0ReadByte_of_data hdata_sm)
        have hacc_w : (accessOf acc true).write = true := by
          unfold accessOf
          rcases hkind.2 with ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, hw⟩
          · rw [hzero] at he; cases he
          · rw [hzero] at he; cases he
          · exact hw
        have hokw_sm : OkWritePage { s with mem := m_ref } (pa + i) :=
          okWritePage_same_page (u := { s with mem := m_ref }) hcfg_sm hacc_w halt_sm hout hi
        exact ⟨hread_s, okWritePage_before (s := s) (t := { s with mem := m_ref }) hinv hcfg_same_sm hokw_sm⟩
      have h2 := (hk_ok s ad hnfault hmod hbytes).2 s (replayWrites dp m_ref) t
        ⟨rfl, hctrl, hdis, hregs', hinv'⟩ hside_k
      refine ⟨⟨?_, ?_⟩, ?_, fun _ => h2.2.2 ht_idle⟩
      · rw [hntot]; exact clsTouchesEl0_append hcls_s (by rw [← hnf]; exact h2.1.1)
      · rw [hntot]; exact ttwWritesInWalk_append httw_s (by rw [← hnf]; exact h2.1.2)
      · intro b v hv; rw [hntot, replayWrites_append, ← hnf]; exact h2.2.1 b v hv

private theorem orig_haveMTE2_false_bind_all {A B : OPred} {β : Type} (k : Bool → M β)
    (hctrl : ∀ s m u, A s m u → OEL0 s m u)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig A B (k false)) :
    Orig A B ((HaveMTE2Ext () : M Bool) >>= k) := by
  have hmr1 : MemReify (HaveMTE2Ext () : M Bool) := by unfold HaveMTE2Ext IsFeatureImplemented; mr_auto
  refine ⟨mr_bind _ k hmr1 hmr, fun s m u hu hside => ?_⟩
  have hfe : featureAt u.regs .FEAT_MTE2 = false := by
    have ho := hctrl s m u hu; rw [featureAt, ← ho.2.2.1.feat]; exact ho.1.noMTE2
  have hbind : ((HaveMTE2Ext () : M Bool) >>= k) u = k false u := by
    unfold HaveMTE2Ext IsFeatureImplemented; change k (featureAt u.regs .FEAT_MTE2) u = k false u; rw [hfe]
  rw [hbind] at hside ⊢; exact hk.2 s m u hu hside

private theorem orig_haveTME_false_bind_all {A B : OPred} {β : Type} (k : Bool → M β)
    (hctrl : ∀ s m u, A s m u → OEL0 s m u)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig A B (k false)) :
    Orig A B ((HaveTME () : M Bool) >>= k) := by
  have hmr1 : MemReify (HaveTME () : M Bool) := by unfold HaveTME IsFeatureImplemented; mr_auto
  refine ⟨mr_bind _ k hmr1 hmr, fun s m u hu hside => ?_⟩
  have hfe : featureAt u.regs .FEAT_TME = false := by
    have ho := hctrl s m u hu; rw [featureAt, ← ho.2.2.1.feat]; exact ho.1.noTME
  have hbind : ((HaveTME () : M Bool) >>= k) u = k false u := by
    unfold HaveTME IsFeatureImplemented; change k (featureAt u.regs .FEAT_TME) u = k false u; rw [hfe]
  rw [hbind] at hside ⊢; exact hk.2 s m u hu hside

private theorem orig_haveMTE2_and_false_all {A B : OPred} {β : Type} (c : Bool) (k : Bool → M β)
    (hctrl : ∀ s m u, A s m u → OEL0 s m u)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig A B (k false)) :
    Orig A B ((do pure ((← do HaveMTE2Ext ()) && c) : M Bool) >>= k) := by
  have h1 : ((do pure ((← do HaveMTE2Ext ()) && c) : M Bool) >>= k) =
      ((HaveMTE2Ext () : M Bool) >>= fun b => k (b && c)) := by
    funext u; simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
    cases (HaveMTE2Ext () : M Bool) u <;> rfl
  rw [h1]
  exact orig_haveMTE2_false_bind_all (fun b => k (b && c)) hctrl (fun b => hmr (b && c)) (by simpa using hk)

private theorem orig_bind_noret_all {A B : OPred} {α β : Type} (p : M α) (f : α → M β)
    (hp : Orig A OFF p) (hmrf : ∀ a, MemReify (f a)) : Orig A B (p >>= f) :=
  orig_bind OFF p f hp (fun a => ⟨hmrf a, fun _ _ _ h => False.elim h⟩)

private theorem orig_physMemTagWrite (hSup : OriginsSupply) (d : AddressDescriptor) (a : AccessDescriptor) (t : BitVec 4) :
    Orig OEL0 OEL0 (PhysMemTagWrite d a t) := by
  unfold PhysMemTagWrite
  exact orig_bind OEL0 _ _ (orig_occ _ ors_EE) (fun l => ofS hSup (Gen.ArmFull.Functions.undefined_PhysMemRetStatus l ()))

/-- `AArch64_TagMemZero` satisfies `Orig OEL0 OEL0` for `DCZero` with arbitrary `tagaccess` (ZERO `noMTE`). -/
theorem orig_tagMemZero (hSup : OriginsSupply) (origAbort : ∀ va f, Orig OTT OFF (AArch64_Abort va f))
    (regval vaddress : BitVec 64) (accdesc_in : AccessDescriptor) (size : Int)
    (hacc : accDcTagB accdesc_in = true) (hzero : accdesc_in.acctype = .AccessType_DCZero) :
    Orig OEL0 OEL0 (AArch64_TagMemZero regval vaddress accdesc_in size) := by
  have hmr_us : ∀ l u, MemReify (undefined_PhysMemRetStatus l u) := fun l _ => (orig_of_origS (Gen.ArmFull.Functions.undefined_PhysMemRetStatus l ())).1
  have hmr_af : ∀ a, MemReify (AlignmentFault a) := fun a => (orig_of_origS (Gen.ArmFull.Functions.AlignmentFault a)).1
  have hmr_ab : ∀ va f, MemReify (AArch64_Abort va f) := fun va f => (origAbort va f).1
  have hmr_ta : ∀ el, MemReify (AArch64_AllocationTagAccessIsEnabled el) := fun el => (RLDirect.ArmFull.Functions.AArch64_AllocationTagAccessIsEnabled el).1
  have hmr_tr : ∀ va a al sz, MemReify (AArch64_TranslateAddress va a al sz) := fun va a al sz => (translateAddress_sideSync va a al sz).1
  have hmr_dbg : ∀ f, MemReify (IsDebugException f) := fun f => (orig_isDebug_ott f).1
  have hmr_ptw : ∀ d a t, MemReify (PhysMemTagWrite d a t) := fun d a t => (orig_physMemTagWrite hSup d a t).1
  have hmr_ew : ∀ st d sz a, MemReify (HandleExternalWriteAbort st d sz a) := fun st d sz a => (orig_of_origS (Gen.ArmFull.Functions.HandleExternalWriteAbort st d sz a)).1
  unfold AArch64_TagMemZero
  dsimp only
  refine orig_bind OEL0 _ _ (orig_bind OEL0 _ _ (orig_occ _ ors_EE) (fun l => ofS hSup (Gen.ArmFull.Functions.undefined_PhysMemRetStatus l ()))) (fun memstatus => ?_)
  refine orig_assert_bind _ _ _ (by mr_auto) (fun _ => ?_)
  by_cases hal : IsAligned__1 vaddress TAG_GRANULE = true
  · simp only [hal, Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
    refine orig_haveMTE2_false_bind_all _ (fun _ _ _ h => h) (fun _ => by mr_auto) ?_
    simp only [Bool.false_eq_true, ite_false, pure_bind]
    refine orig_translateAddress_dcTag_bind hSup.2.2.1 vaddress accdesc_in size hacc hzero _ (fun _ => by mr_auto)
      (fun memaddrdesc hflt => ?_) (fun hs memaddrdesc hnf _ _ => ?_)
    · rw [ite_eq_left hflt]
      refine orig_bind_noret_all _ _ ?_ (fun _ => by mr_auto)
      exact orig_bind OTT _ _ (orig_isDebug_ott _) (fun w3 =>
        orig_ite (w3 = true) _ _ (fun _ => origAbort _ _) (fun _ => origAbort _ _))
    · rw [ite_eq_right (by simp [hnf])]
      refine orig_weaken _ ?_ (oel0At_to_oel0 (hs := hs)) (oimp_refl OEL0)
      refine orig_ite _ _ _ (fun _ => orig_pure () ors_EE) (fun _ => ?_)
      refine orig_bind OEL0 _ _ ?_ (fun _ => orig_pure () ors_EE)
      refine orig_bind OEL0 _ _ ?_ (fun _ => orig_pure _ ors_EE)
      show Orig OEL0 OEL0 (IntRange.forIn' _ _ _)
      unfold IntRange.forIn'
      refine orig_intLoop_inv ors_EE (fun _ _ => True) _ _ (fun _ _ _ => by mr_auto)
        (fun _ _ _ _ => ⟨?_, fun _ _ _ _ _ r _ _ => by cases r <;> trivial⟩) _ _ _ trivial
      refine orig_bind OEL0 _ _ (orig_physMemTagWrite hSup _ _ _) (fun w4 => ?_)
      refine orig_ite (IsFault__2 w4 = true) _ _ (fun _ => orig_bind OEL0 _ _ (ofS hSup (Gen.ArmFull.Functions.HandleExternalWriteAbort _ _ _ _)) (fun _ => orig_pure _ ors_EE)) (fun _ => orig_pure _ ors_EE)
  · have hna : (!IsAligned__1 vaddress TAG_GRANULE) = true := by simp [hal]
    simp only [hna, ite_true]
    refine orig_bind_noret_all _ _ ?_ (fun _ => by mr_auto)
    exact orig_bind OEL0 _ _ (ofS hSup (Gen.ArmFull.Functions.AlignmentFault _)) (fun w0 =>
      orig_weaken _ (origAbort _ w0) (fun _ _ _ h => oel0_idle h) (fun _ _ _ h => h))

/-- `AArch64_DataMemZero` for `accDcTagB` (arbitrary `tagaccess`, ZERO `noMTE`). -/
theorem orig_dataMemZero_tag (hDC : SupplyDcTagTranslate) (ddeps : DataMemZeroDeps)
    (regval vaddress : BitVec 64) (accdesc_in : AccessDescriptor) (size : Int)
    (hacc : accDcTagB accdesc_in = true) (hzero : accdesc_in.acctype = .AccessType_DCZero)
    (hsz0 : 0 ≤ size) (hpage : vaddress.toNat % 4096 + size.toNat ≤ 4096) :
    Orig OEL0 OEL0 (AArch64_DataMemZero regval vaddress accdesc_in size) := by
  let deps := ddeps.setDeps
  have hnonTTW : ∀ u, AccessDescriptor_to_Access_kind accdesc_in ≠ .AK_ttw u := by
    intro u; unfold AccessDescriptor_to_Access_kind; rw [hzero]; intro h; cases h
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
  have hmr_pw : ∀ d sz acc v, MemReify (PhysMemWrite d sz acc none v) := fun d sz acc v =>
    (SSDirect.ArmFull.Functions.PhysMemWrite d sz acc none v).1
  unfold AArch64_DataMemZero
  dsimp only
  refine orig_bind OEL0 _ _ (orig_bind OEL0 _ _ (orig_occ _ ors_EE) (fun l => deps.origUndefStatus l)) (fun memstatus => ?_)
  refine orig_haveMTE2_and_false_all accdesc_in.tagaccess _ (fun _ _ _ h => h) (fun _ => by mr_auto) ?_
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  refine orig_haveMTE2_and_false_all accdesc_in.tagchecked _ (fun _ _ _ h => h) (fun _ => by mr_auto) ?_
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  refine orig_translateAddress_dcTag_bind hDC vaddress accdesc_in size hacc hzero _ (fun _ => by mr_auto)
    (fun memaddrdesc hflt => ?_) (fun hs memaddrdesc hnf hpa_mod hpa_bytes => ?_)
  · rw [ite_eq_left hflt]
    refine orig_bind_noret_all _ _ ?_ (fun _ => by mr_auto)
    exact orig_bind OTT _ _ (orig_isDebug_ott _) (fun w6 =>
      orig_ite (w6 = true) _ _ (fun _ => deps.origAbort _ _) (fun _ => deps.origAbort _ _))
  · rw [ite_eq_right (by simp [hnf])]
    have hbytes : ∀ a, memaddrdesc.paddress.address.toNat ≤ a →
        a < memaddrdesc.paddress.address.toNat + size.toNat → OkWritePage hs a ∧ IsEl0ReadByte hs a := by
      intro a hlo hhi
      have ⟨hr, hw⟩ := hpa_bytes (a - memaddrdesc.paddress.address.toNat) (by omega)
      have ha : memaddrdesc.paddress.address.toNat + (a - memaddrdesc.paddress.address.toNat) = a := by omega
      rw [ha] at hr hw; exact ⟨hw, hr⟩
    refine orig_haveTME_false_bind_all _ (fun _ _ _ h => h.2) (fun _ => by mr_auto) ?_
    simp only [Bool.false_eq_true, ite_false]
    refine orig_bind (OEL0At hs) _ _ ?_ (fun _ => orig_pure () (fun _ _ _ _ h hr => ors_EE _ _ _ _ h.2 hr))
    refine orig_bind (OEL0At hs) _ _ ?_ (fun _ => orig_pure _ (ors_at hs))
    show Orig (OEL0At hs) (OEL0At hs) (IntRange.forIn' _ _ _)
    unfold IntRange.forIn'
    refine orig_intLoop_inv (ors_at hs)
      (fun i st => 0 ≤ i ∧ i ≤ size ∧ (i < size → st.1.paddress.address.toNat = memaddrdesc.paddress.address.toNat + i.toNat))
      _ _ (fun _ _ _ => by mr_auto) (fun i hmem st hinv => ?_) _ _ _ ⟨by dsimp; omega, by dsimp; omega, fun _ => by simp⟩
    obtain ⟨hi0, hile, hpa_eq⟩ := hinv
    have hi_lt : i < size := by
      have hhi := hmem.1.2; dsimp only at hhi; omega
    have hpa_page : memaddrdesc.paddress.address.toNat % 4096 + size.toNat ≤ 4096 := by
      rw [hpa_mod]; exact hpage
    have hpa_end : memaddrdesc.paddress.address.toNat + size.toNat ≤ 2 ^ 56 := by
      have hlt56 := memaddrdesc.paddress.address.isLt
      have hdiv : memaddrdesc.paddress.address.toNat = 4096 * (memaddrdesc.paddress.address.toNat / 4096) + memaddrdesc.paddress.address.toNat % 4096 := by omega
      omega
    have hi_sz : i.toNat + 1 ≤ size.toNat := by omega
    have hpa_cur : st.1.paddress.address.toNat = memaddrdesc.paddress.address.toNat + i.toNat := hpa_eq hi_lt
    have hbyte : ∀ a, st.1.paddress.address.toNat ≤ a → a < st.1.paddress.address.toNat + 1 →
        OkWritePage hs a ∧ IsEl0ReadByte hs a := fun a hlo hhi => hbytes a (by omega) (by omega)
    refine ⟨?_, fun s m u hu hside r t ht => ?_⟩
    · refine orig_haveMTE2_and_false_all accdesc_in.tagchecked _ (fun _ _ _ h => h.2) (fun _ => by mr_auto) ?_
      simp only [Bool.false_eq_true, ite_false]
      refine orig_bind (OEL0At hs) _ _ (orig_physMemWrite_at st.1 1 accdesc_in none _ hs hnonTTW hbyte) (fun w8 => ?_)
      refine orig_ite (IsFault__2 w8 = true) _ _
        (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtWrite _ _ _ _)) (fun _ => orig_pure _ (ors_at hs)))
        (fun _ => orig_pure _ (ors_at hs))
    obtain ⟨wm, vm, hm, ht⟩ := ok_bind ht
    have hwm : wm = false := by
      have hfe : featureAt u.regs .FEAT_MTE2 = false := by
        rw [featureAt, ← hu.2.2.2.1.feat]; exact hu.2.1.noMTE2
      unfold HaveMTE2Ext IsFeatureImplemented at hm
      simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get] at hm
      change EStateM.Result.ok (featureAt u.regs .FEAT_MTE2 && accdesc_in.tagchecked) u = .ok wm vm at hm
      rw [hfe] at hm; cases hm; rfl
    subst hwm
    simp only [Bool.false_eq_true, ite_false] at ht
    obtain ⟨w8, v1, _, ht⟩ := ok_bind ht
    by_cases hf2 : IsFault__2 w8 = true
    · simp only [hf2, ite_true] at ht
      obtain ⟨_, v2, _, ht⟩ := ok_bind ht; cases ht
      dsimp only at *; refine ⟨by omega, by omega, fun hnext => ?_⟩
      rw [addInt1_toNat_eq_all _ (by omega), hpa_cur]; omega
    · simp only [hf2, ite_false] at ht; cases ht
      dsimp only at *; refine ⟨by omega, by omega, fun hnext => ?_⟩
      rw [addInt1_toNat_eq_all _ (by omega), hpa_cur]; omega

private theorem align_bits_mod_zero (regval : BitVec 64) (sz : Nat) (hpos : 0 < sz) (hle : sz ≤ 2048) :
    (Align_bits regval (sz : Int)).toNat % sz = 0 := by
  have h1 : (regval.toNat / sz) * sz < 2 ^ 64 := by
    have := Nat.div_mul_le_self regval.toNat sz
    have := regval.isLt; omega
  have hmul : fdiv_int (Int.ofNat regval.toNat) (sz : Int) * (sz : Int) = (((regval.toNat / sz) * sz : Nat) : Int) := by
    unfold fdiv_int
    have hlt1 : (Int.ofNat regval.toNat <b (0 : Int)) = false := by
      change decide ((regval.toNat : Int) < 0) = false; simp only [decide_eq_false_iff_not]; omega
    have hlt2 : ((sz : Int) <b (0 : Int)) = false := by
      simp only [decide_eq_false_iff_not]; omega
    simp only [hlt1, hlt2, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false]
    rfl
  have heq : (Align_bits regval (sz : Int)).toNat = (regval.toNat / sz) * sz := by
    unfold Align_bits Slice_int Align_int
    simp only [Sail.BitVec.castWidth, Sail.BitVec.length, BitVec.toNatInt,
      Sail.get_slice_int, Sail.Int.toNatChecked]
    rw [hmul]
    change (BitVec.extractLsb' 0 64 (BitVec.ofInt (0 + 64 + 1) (((regval.toNat / sz) * sz : Nat) : Int))).toNat = _
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hlt65 : ((regval.toNat / sz * sz : Nat) : Int) % ((2 ^ (0 + 64 + 1) : Nat) : Int) = ((regval.toNat / sz * sz : Nat) : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hlt65, Int.toNat_natCast, Nat.mod_eq_of_lt h1]
  rw [heq, Nat.mul_mod_left]

private theorem align_bits_page_bound_sz (regval : BitVec 64) (sz : Nat)
    (hpos : 0 < sz) (hle : sz ≤ 2048) (hdvd : sz ∣ 4096) :
    (Align_bits regval (sz : Int)).toNat % 4096 + sz ≤ 4096 := by
  have hal := align_bits_mod_zero regval sz hpos hle
  obtain ⟨k, hk⟩ := hdvd
  have hmod2 : ((Align_bits regval (sz : Int)).toNat % 4096) % sz = 0 := by
    rw [hk, Nat.mod_mul_right_mod]; exact hal
  have hlt : (Align_bits regval (sz : Int)).toNat % 4096 < 4096 := Nat.mod_lt _ (by omega)
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod2
  rw [hq] at hlt ⊢; rw [hk] at hlt ⊢
  have hqk : q + 1 ≤ k := Nat.lt_of_mul_lt_mul_left hlt
  have hle2 : sz * (q + 1) ≤ sz * k := Nat.mul_le_mul_left sz hqk
  rw [Nat.mul_add, Nat.mul_one] at hle2; exact hle2

private theorem align_bits_page_bound (regval : BitVec 64) (bs : BitVec 4)
    (hle : (Sail.Int.toNatChecked (4 *i (2 ^i (bs.toNat : Int))) ≤b MAX_ZERO_BLOCK_SIZE) = true) :
    (Align_bits regval (Sail.Int.toNatChecked (4 *i (2 ^i (bs.toNat : Int))) : Int)).toNat % 4096 +
      Sail.Int.toNatChecked (4 *i (2 ^i (bs.toNat : Int))) ≤ 4096 := by
  have hcases : bs = 0#4 ∨ bs = 1#4 ∨ bs = 2#4 ∨ bs = 3#4 ∨ bs = 4#4 ∨ bs = 5#4 ∨ bs = 6#4 ∨ bs = 7#4 ∨
      bs = 8#4 ∨ bs = 9#4 ∨ bs = 10#4 ∨ bs = 11#4 ∨ bs = 12#4 ∨ bs = 13#4 ∨ bs = 14#4 ∨ bs = 15#4 := by
    have := bs.isLt
    match bs with
    | ⟨n, hn⟩ =>
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
             n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [BitVec.ofNat]
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; revert hle; decide)
    | exact align_bits_page_bound_sz regval _ (by decide) (by decide) (by decide)

private theorem createAccDescDCZero_orig (hSup : OriginsSupply) (tagaccess tagchecked : Bool) :
    Orig OEL0 OEL0 (CreateAccDescDCZero tagaccess tagchecked) := by
  unfold CreateAccDescDCZero
  refine orig_bind OEL0 _ _ (ofS hSup (Gen.ArmFull.Functions.NewAccDesc _)) (fun ad => ?_)
  refine orig_bind OEL0 _ _ ?_ (fun _ => orig_pure _ ors_EE)
  refine orig_haveTME_false_bind_all _ (fun _ _ _ h => h) (fun b => by
    cases b
    · exact mr_pure _
    · exact mr_bind _ _ (mr_readReg _) (fun _ => mr_pure _)) ?_
  simp only [Bool.false_eq_true, ite_false]; exact orig_pure _ ors_EE

private theorem createAccDescDCZero_post (tagaccess tagchecked : Bool) :
    OrigPost (CreateAccDescDCZero tagaccess tagchecked : M AccessDescriptor)
      (fun acc => accDcTagB acc = true ∧ acc.acctype = .AccessType_DCZero) := by
  intro s m st hu acc t h
  unfold CreateAccDescDCZero at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, _, ha5, ha6, ha7, _, ha9, hr1⟩ := Builders.newAccDesc_post .AccessType_DCZero hu h1
  have hu1 : OEL0 s m v1 := ⟨hu.1, hu.2.1, originRegsEq_of_regs hr1 hu.2.2.1, hu.2.2.2⟩
  obtain ⟨w2, v2, h2, h⟩ := ok_bind h
  have hw2 : w2 = false := Builders.tme_branch_false hu1 h2
  cases h
  have hread : ad.read = false := by
    unfold NewAccDesc at h1
    obtain ⟨_, v1a, _, h1⟩ := ok_bind h1
    obtain ⟨_, v1b, _, h1⟩ := ok_bind h1
    obtain ⟨_, v1c, _, h1⟩ := ok_bind h1
    obtain ⟨_, v1d, _, h1⟩ := ok_bind h1
    obtain ⟨_, v1e, _, h1⟩ := ok_bind h1
    cases h1; rfl
  simp only [accDcTagB, ha1, ha2, ha3, hread, ha5, ha6, ha7, ha9, hw2]
  decide

/-- `AArch64_MemZero` satisfies `Orig OEL0 OEL0` for ALL `cachetype` (ZERO `noMTE`). -/
theorem orig_memZero (hSup : OriginsSupply) (ddeps : DataMemZeroDeps) (regval : BitVec 64) (cachetype : CacheType) :
    Orig OEL0 OEL0 (AArch64_MemZero regval cachetype) := by
  have hmr_cad : ∀ ta tc, MemReify (CreateAccDescDCZero ta tc) := fun ta tc => (createAccDescDCZero_orig hSup ta tc).1
  have hmr_tmz : ∀ rv va a sz, MemReify (AArch64_TagMemZero rv va a sz) := fun rv va a sz => by
    unfold AArch64_TagMemZero; dsimp only
    have hmr_us : ∀ l u, MemReify (undefined_PhysMemRetStatus l u) := fun l _ => (orig_of_origS (Gen.ArmFull.Functions.undefined_PhysMemRetStatus l ())).1
    have hmr_af : ∀ a, MemReify (AlignmentFault a) := fun a => (orig_of_origS (Gen.ArmFull.Functions.AlignmentFault a)).1
    have hmr_ab : ∀ va f, MemReify (AArch64_Abort va f) := fun va f => (ddeps.setDeps.origAbort va f).1
    have hmr_ta : ∀ el, MemReify (AArch64_AllocationTagAccessIsEnabled el) := fun el => (RLDirect.ArmFull.Functions.AArch64_AllocationTagAccessIsEnabled el).1
    have hmr_tr : ∀ va a al sz, MemReify (AArch64_TranslateAddress va a al sz) := fun va a al sz => (translateAddress_sideSync va a al sz).1
    have hmr_dbg : ∀ f, MemReify (IsDebugException f) := fun f => (orig_isDebug_ott f).1
    have hmr_ptw : ∀ d a t, MemReify (PhysMemTagWrite d a t) := fun d a t => (orig_physMemTagWrite hSup d a t).1
    have hmr_ew : ∀ st d sz a, MemReify (HandleExternalWriteAbort st d sz a) := fun st d sz a => (orig_of_origS (Gen.ArmFull.Functions.HandleExternalWriteAbort st d sz a)).1
    mr_auto
  have hmr_dmz : ∀ rv va a sz, MemReify (AArch64_DataMemZero rv va a sz) := fun rv va a sz => by
    unfold AArch64_DataMemZero; dsimp only
    let deps := ddeps.setDeps
    have hmr_us : ∀ l u, MemReify (undefined_PhysMemRetStatus l u) := fun l _ => (deps.origUndefStatus l).1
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
    have hmr_pw : ∀ d sz acc v, MemReify (PhysMemWrite d sz acc none v) := fun d sz acc v =>
      (SSDirect.ArmFull.Functions.PhysMemWrite d sz acc none v).1
    mr_auto
  unfold AArch64_MemZero
  dsimp only
  refine orig_bind OEL0 _ _ (orig_readReg _ ors_EE) (fun w0 => ?_)
  refine orig_assert_bind _ _ _ (by mr_auto) (fun hle => ?_)
  refine orig_haveMTE2_false_bind_all _ (fun _ _ _ h => h) (fun _ => by mr_auto) ?_
  simp only [Bool.false_eq_true, ite_false]
  refine orig_bind_post (CreateAccDescDCZero _ _) _
    (fun acc => accDcTagB acc = true ∧ acc.acctype = .AccessType_DCZero)
    (createAccDescDCZero_orig hSup _ _)
    (fun s m u hu _ a t ht => createAccDescDCZero_post _ _ s m u hu a t ht)
    (fun _ => by mr_auto) (fun acc ⟨hacc, hzero⟩ => ?_)
  let sz : Nat := Sail.Int.toNatChecked (4 *i (2 ^i (_get_DCZID_EL0_Type_BS w0).toNat))
  let vaddr : BitVec 64 := Align_bits regval sz
  have hdata : Orig OEL0 OEL0 (if ((BEq.beq cachetype CacheType.CacheType_Data) || (BEq.beq cachetype CacheType.CacheType_Data_Tag)) = true
      then AArch64_DataMemZero regval vaddr acc sz else pure ()) :=
    orig_ite (((BEq.beq cachetype CacheType.CacheType_Data) || (BEq.beq cachetype CacheType.CacheType_Data_Tag)) = true) _ _
      (fun _ => orig_dataMemZero_tag hSup.2.2.1 ddeps regval vaddr acc sz hacc hzero (by omega) (by
        have h := align_bits_page_bound regval (_get_DCZID_EL0_Type_BS w0) hle
        simpa [vaddr, sz] using h))
      (fun _ => orig_pure () ors_EE)
  refine orig_ite (((BEq.beq cachetype CacheType.CacheType_Tag) || (BEq.beq cachetype CacheType.CacheType_Data_Tag)) = true) _ _
    (fun _ => orig_bind OEL0 _ _ (orig_tagMemZero hSup ddeps.setDeps.origAbort regval vaddr acc sz hacc hzero) (fun _ => hdata))
    (fun _ => hdata)


private theorem addInt_toNat_eq (pa : BitVec 56) (k : Nat) (hlt : pa.toNat + k < 2 ^ 56) :
    (BitVec.addInt pa (k : Int)).toNat = pa.toNat + k := by
  simp only [BitVec.addInt, BitVec.toNat_add, BitVec.toNat_ofInt]
  have hcast : ((k : Int) % (2 ^ 56 : Nat)).toNat = k := by omega
  rw [hcast, Nat.mod_eq_of_lt hlt]

private theorem addInt1_toNat_eq (pa : BitVec 56) (hlt : pa.toNat + 1 < 2 ^ 56) :
    (BitVec.addInt pa 1).toNat = pa.toNat + 1 := by
  simpa using addInt_toNat_eq pa 1 hlt

private theorem size_cases_of_assert (size : Nat)
    (h : ((size == 1) || ((size == 2) || ((size == 4) || ((size == 8) || (size == 16))))) = true) :
    size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

/-- `MemReify` closure for `IntRange.forIn'.loop`. -/

private theorem bind_assoc_orig {A B : OPred} {α β γ : Type}
    (p : M α) (f : α → M β) (g : β → M γ)
    (h : Orig A B (p >>= fun a => f a >>= g)) :
    Orig A B ((p >>= f) >>= g) := by
  have he : ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := by
    funext s; simp only [Bind.bind, EStateM.bind]; cases p s <;> rfl
  rw [he]; exact h

private theorem bind_pure_orig {A B : OPred} {α β : Type} (a : α) (f : α → M β)
    (h : Orig A B (f a)) : Orig A B ((pure a : M α) >>= f) := h



theorem orig_memSingle_read_nf (hNF : SupplySveNfTranslate) (deps : MemSingleReadDeps)
    (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool)
    (hacc : accInScopeNFB accdesc_in = true)
    (hdata : accdesc_in.acctype ≠ .AccessType_IFETCH)
    (hrw : accdesc_in.read = true ∨ accdesc_in.write = true) :
    Orig OEL0 OEL0 (AArch64_MemSingle_read__1 address size accdesc_in aligned ispair) := by
  have hmr_phys : ∀ d sz a, MemReify (PhysMemRead d sz a none) := fun d sz a =>
    (SSDirect.ArmFull.Functions.PhysMemRead d sz a none).1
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
  have hmr_er : ∀ st d sz a, MemReify (HandleExternalReadAbort st d sz a) := fun st d sz a => (deps.origExtRead st d sz a).1
  have hmr_tc := deps.mrTagChecked
  have hmr_ft := deps.mrFailTx
  have hmr_ct := deps.mrCheckTag
  have hmr_tf := deps.mrTagFault
  have hmr_sp := deps.mrSpeLS
  have hmr_tx := deps.mrMemHasTx
  -- Step-by-step closure of `AArch64_MemSingle_read__1`
  unfold AArch64_MemSingle_read__1
  refine orig_assert_bind _ _ _ ?_ (fun hsz_b => ?_); · mr_auto
  have hsz := size_cases_of_assert size hsz_b
  refine orig_bind OEL0 _ _ (mapG origClosedE _ _ (orig_bind OEL0 _ _ (orig_occ _ ors_EE) (fun l => deps.origUndefBV l _))) (fun vn => ?_)
  refine orig_bind OEL0 _ _ deps.origHaveLSE2 (fun w0 => ?_)
  -- Factor the post-alignment continuation once we have `hpage : address.toNat % 4096 + size ≤ 4096`
  suffices hpost : address.toNat % 4096 + size ≤ 4096 → _ by
    refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · refine bind_assoc_orig _ _ _ ?_
      unfold AllInAlignedQuantity
      refine bind_assoc_orig _ _ _ ?_
      refine orig_assert_bind _ _ _ ?_ (fun _ => ?_); · mr_auto
      refine bind_pure_orig _ _ ?_
      refine orig_assert_bind _ _ _ ?_ (fun hal => hpost (page_bound_of_allInAligned16 address size hsz hal)); mr_auto
    · refine orig_assert_bind _ _ _ ?_ (fun hal => hpost (page_bound_of_isAligned address size hsz hal)); mr_auto
  intro hpage
  -- HaveMTE2Ext = false -> accdesc = accdesc_in
  refine orig_haveMTE2_and_bind accdesc_in.tagchecked _ (oimp_refl OEL0) ?_ ?_; · intro _; mr_auto
  simp only [Bool.false_eq_true, ite_false]
  refine bind_pure_orig _ _ ?_
  -- AArch64_TranslateAddress
  refine orig_translateAddress_nf_bind hNF address accdesc_in aligned size hacc _ ?_ ?_; · intro _; mr_auto
  intro hs memaddrdesc hpf
  -- Case on IsFault memaddrdesc
  by_cases hflt : IsFault memaddrdesc = true
  · rw [ite_eq_left hflt]
    exact orig_bind OFF _ _ (oel0At_of_oel0_off (deps.origAbort _ _)) (fun _ =>
      ⟨by mr_auto, fun _ _ _ h => h.elim⟩)
  · have hnf : IsFault memaddrdesc = false := Bool.eq_false_iff.mpr hflt
    rw [ite_eq_right hflt]
    obtain ⟨hpa_mod, hpage_ok⟩ := hpf hnf
    have hpa_lt : memaddrdesc.paddress.address.toNat + size ≤ 2 ^ 56 := by
      have := memaddrdesc.paddress.address.isLt
      omega
    have hbytes : ∀ a, memaddrdesc.paddress.address.toNat ≤ a →
        a < memaddrdesc.paddress.address.toNat + size → IsEl0ReadByte hs a := by
      intro a hlo hhi
      have hi : address.toNat % 4096 + (a - memaddrdesc.paddress.address.toNat) < 4096 := by omega
      have h1 := (hpage_ok hdata hrw (a - memaddrdesc.paddress.address.toNat) hi).1
      rwa [Nat.add_sub_cancel' hlo] at h1
    -- HaveTME = false
    refine orig_haveTME_bind _ oel0At_to_oel0 ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    -- HaveMTE2Ext = false
    refine orig_haveMTE2_and_bind accdesc_in.tagchecked _ oel0At_to_oel0 ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    -- SPESampleInFlight = false
    refine orig_readIdle_bind _ (fun _ _ _ h => oel0_idle h.2) ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    -- atomic + memstatus
    refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBool l))) (fun atomic0 => ?_)
    refine orig_bind (OEL0At hs) _ _ (orig_ite _ _ _ (fun _ => orig_pure _ (ors_at hs)) (fun _ =>
      orig_ite _ _ _ (fun _ =>
        orig_bind (OEL0At hs) _ _ (orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origCU _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))) (fun _ =>
        orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origAlignFault _)) (fun _ => orig_bind OFF _ _ (oel0At_of_oel0_off (deps.origAbort _ _)) (fun _ => orig_pure _ (fun _ _ _ _ h _ => h.elim)))) (fun _ => orig_pure _ (ors_at hs))))
      (fun _ => orig_ite _ _ _ (fun _ => orig_pure _ (ors_at hs)) (fun _ => oel0At_of_oel0 (deps.origImpdef _))))) (fun atomic => ?_)
    refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefStatus l))) (fun memstatus0 => ?_)
    -- Now the 3 PhysMemRead branches!
    refine orig_weaken _ ?_ (oimp_refl (OEL0At hs)) (oel0At_to_oel0 (hs := hs))
    refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · -- Branch 1: single atomic PhysMemRead of `size` bytes
      refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_physMemRead_at memaddrdesc size accdesc_in none hs hbytes)) (fun w16 => ?_)
      refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))
    · refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
      · -- Branch 2: aligned pair (two halfsize PhysMemReads)
        refine orig_assert_bind _ _ _ ?_ (fun hsz816 => ?_); · mr_auto
        have hhalf : Sail.Int.toNatChecked (Int.ediv size 2) = size / 2 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hsz816
          rcases hsz816 with rfl | rfl <;> decide
        have hhalf_pos : size = 8 ∨ size = 16 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hsz816; exact hsz816
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBV l _)))) (fun _ => ?_)
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBV l _)))) (fun _ => ?_)
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_physMemRead_at memaddrdesc _ accdesc_in none hs (fun a hlo hhi => hbytes a hlo (by omega)))) (fun _ => ?_)
        refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => ?_)) (fun _ => ?_)
        all_goals
          refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_physMemRead_at _ _ accdesc_in none hs (fun a hlo hhi => ?_))) (fun _ => ?_)
          · dsimp only at hlo hhi
            rw [show (BitVec.addInt memaddrdesc.paddress.address (Sail.Int.toNatChecked (Int.ediv size 2) : Int)).toNat = memaddrdesc.paddress.address.toNat + size / 2 by rw [hhalf]; exact addInt_toNat_eq memaddrdesc.paddress.address (size / 2) (by omega)] at hlo hhi
            exact hbytes a (by omega) (by omega)
          · refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))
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
        have hbyte_i : ∀ a, lv.1.paddress.address.toNat ≤ a → a < lv.1.paddress.address.toNat + 1 → IsEl0ReadByte hs a := by
          intro a hlo hhi
          exact hbytes a (by omega) (by omega)
        have hstep_orig : Orig (OEL0At hs) (OEL0At hs) (do
            let w__19 ← PhysMemRead lv.1 1 accdesc_in none
            if (IsFault__2 w__19.1 : Bool) then HandleExternalReadAbort w__19.1 lv.1 1 accdesc_in else pure ()
            pure (ForInStep.yield ({ lv.1 with paddress := { lv.1.paddress with address := BitVec.addInt lv.1.paddress.address 1 } },
              w__19.1, Sail.BitVec.updateSubrange lv.2.2 (Sail.Int.toNatChecked ((8 *i i) +i 7))
                (Sail.Int.toNatChecked (8 *i i)) (Sail.BitVec.castWidth w__19.2)))) := by
          refine orig_bind (OEL0At hs) _ _ (orig_physMemRead_at lv.1 1 accdesc_in none hs hbyte_i) (fun w19 => ?_)
          refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))
        refine ⟨hstep_orig, fun _ _ _ _ _ r t hr => ?_⟩
        -- Extract that `r` is `.yield` with `paddress.address = BitVec.addInt lv.1.paddress.address 1`
        dsimp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at hr
        cases hp1 : PhysMemRead lv.1 1 accdesc_in none _ with
        | error _ _ => rw [hp1] at hr; cases hr
        | ok w19 t1 =>
          rw [hp1] at hr; dsimp only at hr
          by_cases hf2 : IsFault__2 w19.1 = true
          · rw [ite_eq_left hf2] at hr; dsimp only [EStateM.bind] at hr
            cases hp2 : HandleExternalReadAbort w19.1 lv.1 1 accdesc_in t1 with
            | error _ _ => rw [hp2] at hr; cases hr
            | ok _ t2 =>
              rw [hp2] at hr; dsimp only [EStateM.bind, EStateM.pure] at hr
              simp only [EStateM.Result.ok.injEq] at hr
              rcases hr with ⟨rfl, _⟩
              dsimp only
              refine ⟨by omega, by omega, fun hi_next => ?_⟩
              rw [addInt1_toNat_eq lv.1.paddress.address (by omega), hpa_cur1]
              omega
          · rw [ite_eq_right hf2] at hr; dsimp only [EStateM.bind, EStateM.pure] at hr
            simp only [EStateM.Result.ok.injEq] at hr
            rcases hr with ⟨rfl, _⟩
            dsimp only
            refine ⟨by omega, by omega, fun hi_next => ?_⟩
            rw [addInt1_toNat_eq lv.1.paddress.address (by omega), hpa_cur1]
            omega


theorem orig_memSingle_read_nf_b (hNF : SupplySveNfTranslate) (deps : MemSingleReadDeps)
    (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool) (hacc : accDataReadNFB accdesc_in = true) :
    Orig OEL0 OEL0 (AArch64_MemSingle_read__1 address size accdesc_in aligned ispair) := by
  simp only [accDataReadNFB, accInScopeNFB', Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true] at hacc
  refine orig_memSingle_read_nf hNF deps address size accdesc_in aligned ispair ?_ ?_ hacc.2
  · simp only [accInScopeNFB, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨⟨hacc.1.1.1.1.1.1.1.1, hacc.1.1.1.1.1.1.1.2⟩, ?_⟩, hacc.1.1.1.1.1.2⟩,
      hacc.1.1.1.1.2⟩, hacc.1.1.1.2⟩, hacc.1.1.2⟩
    cases h : accdesc_in.acctype <;> simp [translateKindB, h] at hacc ⊢
  · intro heq; rw [heq] at hacc; exact Bool.noConfusion hacc.1.2

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
