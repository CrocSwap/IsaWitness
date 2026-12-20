/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemLeaves

@[expose] public noncomputable section
/-!
# D2731: `Orig` proofs for EL0 single-access memory wrappers

* `alignBits_toNat`, `page_bound_of_isAligned`, `page_bound_of_allInAligned16`:
  alignment assertions guarantee `[va, va + size)` lies within one 4 KiB page.
* `orig_assert_bind`, `orig_ite`, `orig_readIdle_bind`, `orig_isFeatureImplemented_bind`:
  control-flow combinators that propagate `OriginControls` / `Idle` / `assert` facts.
* `orig_translateAddress_bind`: binds `AArch64_TranslateAddress` and exposes the 4 KiB page
  `IsEl0ReadByte s` and `OkWritePage s` facts on non-faulting returns.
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

/-! ## Alignment implies same 4 KiB page -/

private theorem alignBits_toNat (x : BitVec 64) (n : Nat) :
    (Align_bits x (n : Int)).toNat = x.toNat / n * n := by
  have fdiv : fdiv_int (Int.ofNat x.toNat) (n : Int) =
      Int.ofNat (x.toNat / n) := by
    have nx : ¬ (x.toNat : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
    have nn : ¬ (n : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
    simp [fdiv_int, nx, nn, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
  have below : x.toNat / n * n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt
  unfold Align_bits Align_int
  rw [show Sail.BitVec.toNatInt x = Int.ofNat x.toNat from rfl, fdiv]
  change (Sail.BitVec.castWidth (Slice_int (Int.ofNat (x.toNat / n * n)) 0 64) : BitVec 64).toNat = _
  simp only [Slice_int]
  have cw : ∀ {w1 w2 : Nat} (v : BitVec w1) (h : w1 = w2),
      (Sail.BitVec.castWidth (m := w2) v).toNat = v.toNat := by
    intro w1 w2 v h; subst h; simp [Sail.BitVec.castWidth]
  rw [cw _ rfl, cw _ rfl]
  have below65 : x.toNat / n * n < 2 ^ 65 := Nat.lt_trans below (by decide)
  simp only [get_slice_int, show Sail.Int.toNatChecked 0 = 0 by decide, BitVec.extractLsb'_toNat,
             Nat.shiftRight_zero]
  change (BitVec.ofInt 65 ((x.toNat / n * n : Nat) : Int)).toNat % 2 ^ 64 = _
  simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt below65,
             Nat.mod_eq_of_lt below]

theorem page_bound_of_isAligned (va : BitVec 64) (size : Nat)
    (hsz : size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16)
    (hal : IsAligned__1 va size = true) :
    va.toNat % 4096 + size ≤ 4096 := by
  unfold IsAligned__1 at hal
  have heq := congrArg BitVec.toNat (beq_iff_eq.mp hal)
  rw [alignBits_toNat] at heq
  rcases hsz with rfl | rfl | rfl | rfl | rfl <;> omega

theorem page_bound_of_allInAligned16 (va : BitVec 64) (size : Nat)
    (hsz : size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16)
    (hal : ((Align_bits (BitVec.subInt (BitVec.addInt va size) 1) 16) == (Align_bits va 16)) = true) :
    va.toNat % 4096 + size ≤ 4096 := by
  have heq := congrArg BitVec.toNat (beq_iff_eq.mp hal)
  rw [show (16 : Int) = ((16 : Nat) : Int) from rfl, alignBits_toNat, alignBits_toNat] at heq
  have hsub : (BitVec.subInt (BitVec.addInt va size) 1).toNat = (va.toNat + size - 1) % 2 ^ 64 := by
    rcases hsz with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [BitVec.subInt, BitVec.addInt, BitVec.toNat_sub, BitVec.toNat_add,
        BitVec.toNat_ofInt]
      have := va.isLt
      omega
  rw [hsub] at heq
  have hlt := va.isLt
  rcases hsz with rfl | rfl | rfl | rfl | rfl <;> omega

/-! ## Control-flow combinators for `Orig` -/

theorem orig_assert_bind {A B : OPred} {β : Type} (c : Bool) (msg : String) (f : Unit → M β)
    (hmr : MemReify (f ()))
    (hf : c = true → Orig A B (f ())) :
    Orig A B ((ArmFull.assert c msg : M Unit) >>= f) := by
  cases c with
  | false =>
    refine ⟨mr_bind _ _ (mr_throw (.Assertion msg)) (fun _ => hmr), fun s m u _ _ => ?_⟩
    have herr : ((ArmFull.assert false msg : M Unit) >>= f) u = .error (.Assertion msg) u := rfl
    have hnev : newEvents u (((ArmFull.assert false msg : M Unit) >>= f) u) = [] :=
      newEvents_of (d := []) (by rw [herr]; simp [finSt])
    rw [hnev, herr]
    exact ⟨⟨clsTouchesEl0_nil s, ttwWritesInWalk_nil s⟩, (fun _ _ h => by cases h), fun hi => hi⟩
  | true =>
    have he : ((ArmFull.assert true msg : M Unit) >>= f) = f () := by funext u; rfl
    rw [he]; exact hf rfl

theorem orig_ite {A B : OPred} {α : Type} (c : Prop) [Decidable c] (p q : M α)
    (hp : c → Orig A B p) (hq : ¬ c → Orig A B q) :
    Orig A B (if c then p else q) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact hp hc
  · rw [ite_eq_right hc]; exact hq hc

theorem orig_readIdle_bind {A B : OPred} {β : Type} (f : Bool → M β)
    (hIdle : ∀ s m u, A s m u → Register.SPESampleInFlight.get u.regs = false)
    (hmr : ∀ b, MemReify (f b))
    (hf : Orig A B (f false)) :
    Orig A B ((readReg Register.SPESampleInFlight : M Bool) >>= f) := by
  refine ⟨mr_bind _ _ (mr_readReg _) hmr, fun s m u hu hside => ?_⟩
  have hid : Register.SPESampleInFlight.get u.regs = false := hIdle s m u hu
  have he : ((readReg Register.SPESampleInFlight : M Bool) >>= f) u = f false u := by
    change f (Register.SPESampleInFlight.get u.regs) u = f false u
    rw [hid]
  rw [he] at hside ⊢
  exact hf.2 s m u hu hside

theorem orig_isFeatureImplemented_bind {B : OPred} {β : Type} (feat : Feature) (b : Bool)
    (hfeat : ∀ s, OriginControls s → featureAt s.regs feat = b)
    (f : Bool → M β)
    (hmr : ∀ x, MemReify (f x))
    (hf : Orig OEL0 B (f b)) :
    Orig OEL0 B (IsFeatureImplemented feat >>= f) := by
  refine ⟨mr_bind _ _ (by unfold IsFeatureImplemented; exact mr_bind _ _ (mr_readReg _) (fun _ => mr_pure _)) hmr,
    fun s m u hu hside => ?_⟩
  have hfeq : (GetElem?.getElem! (Register.FeatureImpl.get u.regs)
      (Sail.Int.toNatChecked (num_of_Feature feat))) = b := by
    have h1 := hfeat s hu.1
    unfold featureAt at h1
    change u.regs.FeatureImpl[Sail.Int.toNatChecked (num_of_Feature feat)]! = b
    rw [← hu.2.2.1.feat]
    exact h1
  have he : (IsFeatureImplemented feat >>= f) u = f b u := by
    unfold IsFeatureImplemented
    change f (GetElem?.getElem! (Register.FeatureImpl.get u.regs)
      (Sail.Int.toNatChecked (num_of_Feature feat))) u = f b u
    rw [hfeq]
  rw [he] at hside ⊢
  exact hf.2 s m u hu hside

/-! ## `AArch64_TranslateAddress` bind exposing 4 KiB page EL0/write origins -/

theorem orig_translateAddress_bind (hTE : SupplyTranslateEquiv) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (hacc : AccInScopeV2 acc)
    {B : OPred} {β : Type} (k : AddressDescriptor → M β)
    (hmr : ∀ ad, MemReify (k ad))
    (hk : ∀ (hs : State) (ad : AddressDescriptor),
      (IsFault ad = false →
        ad.paddress.address.toNat % 4096 = va.toNat % 4096 ∧
        (acc.acctype ≠ .AccessType_IFETCH → (acc.read = true ∨ acc.write = true) →
          ∀ i, va.toNat % 4096 + i < 4096 →
            IsEl0ReadByte hs (ad.paddress.address.toNat + i) ∧
            (acc.write = true → OkWritePage hs (ad.paddress.address.toNat + i)))) →
      Orig (fun s m u => s = hs ∧ OEL0 s m u) B (k ad)) :
    Orig OEL0 B (AArch64_TranslateAddress va acc aligned size >>= k) := by
  refine ⟨mr_bind _ _ (translateAddress_sideSync va acc aligned size).1 hmr, fun s m_ref u hu hside => ?_⟩
  obtain ⟨hctrl, hdis, hregs, hinv⟩ := hu
  obtain ⟨dp, hep, hmp⟩ := (translateAddress_sideSync va acc aligned size).1 u
  have hnp : newEvents u (AArch64_TranslateAddress va acc aligned size u) = dp := newEvents_of hep
  cases hpu : AArch64_TranslateAddress va acc aligned size u with
  | error e t =>
    rw [bind_err hpu] at hside ⊢
    have h1 := (orig_translateAddress hTE va acc aligned size hacc).2 s m_ref u
      ⟨hctrl, hdis, hregs, hinv⟩ (by rw [hpu]; exact hside)
    rw [hpu] at h1
    exact ⟨h1.1, (fun _ _ h => by cases h), h1.2.2⟩
  | ok ad t =>
    rw [bind_ok hpu] at hside ⊢
    rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
    obtain ⟨df, hef, hmf⟩ := hmr ad t
    have htot : (finSt (k ad t)).events.toList = u.events.toList ++ (dp ++ df) := by
      rw [hef, hep, List.append_assoc]
    have hntot : newEvents u (k ad t) = dp ++ df := newEvents_of htot
    have hnf : newEvents t (k ad t) = df := newEvents_of hef
    rw [hntot, side_append] at hside
    have hside_p : Side armCls u.mem m_ref (newEvents u (AArch64_TranslateAddress va acc aligned size u)) := by
      rw [hnp]; exact hside.1
    obtain ⟨c, hc⟩ := hctrl.cfgAll va
    have hscope : SupplyScopeV2 {u with mem := m_ref} va acc c :=
      supplyScopeV2_of_originInScope (hctrl.inScope u m_ref va acc c hregs hinv hc hacc.1 hacc.2.1 hacc.2.2.1 hacc.2.2.2)
    obtain ⟨ad_ref, t_ref, alt, _, hsync, _, hm_replay, halt, hagree, hra, hm_upd, hcls_p, httw_p⟩ :=
      translateAddress_side_origins hTE (s := s) hscope hside_p
    rw [hpu] at hsync
    dsimp only [withMem] at hsync
    simp only [EStateM.Result.ok.injEq] at hsync
    obtain ⟨rfl, ht_eq⟩ := hsync
    have ht_regs : t.regs = t_ref.regs := by rw [ht_eq]
    have hcfg_same : ∀ x, cfgAt {u with mem := m_ref} x = cfgAt s x :=
      hctrl.cfgSame {u with mem := m_ref} hregs
    have hregs' : OriginRegsEq s.regs t.regs := originRegsEq_of_regs ht_regs (originRegsEq_of_regsAfter hregs hra)
    have hinv' : TakenMem s (replayWrites dp m_ref) := by
      rw [← hnp, ← hm_replay, hm_upd]
      exact takenMem_applyUpdate hinv hc halt (fun x c' hc' => hctrl.cfgUniform x va c' c hc' hc)
    have hpage_facts : IsFault ad = false →
        ad.paddress.address.toNat % 4096 = va.toNat % 4096 ∧
        (acc.acctype ≠ .AccessType_IFETCH → (acc.read = true ∨ acc.write = true) →
          ∀ i, va.toNat % 4096 + i < 4096 →
            IsEl0ReadByte s (ad.paddress.address.toNat + i) ∧
            (acc.write = true → OkWritePage s (ad.paddress.address.toNat + i))) := by
      intro hnfault
      have hag := hagree.2
      cases hout : alt.outcome with
      | fault k lv =>
        rw [hout] at hag
        unfold IsFault at hnfault
        rw [hag.1] at hnfault
        cases k <;> exact absurd hnfault (by decide)
      | ok pa attrs nG gp =>
        rw [hout] at hag
        have hpa : ad.paddress.address.toNat = pa := hag.2.1
        rw [hpa]
        refine ⟨ok_pa_mod4096 halt hout, fun hdata hrw_acc i hi => ?_⟩
        have hbounds := hctrl.cfgBounds va c hc
        have hcfg_same_sm : ∀ x, cfgAt {s with mem := m_ref} x = cfgAt s x := hctrl.cfgSame {s with mem := m_ref} (originRegsEq_refl s.regs)
        have hcfg_sm : cfgAt {s with mem := m_ref} va = some c := by rw [hcfg_same_sm va]; exact hc
        have hfetch : (accessOf acc aligned).fetch = false := by
          unfold accessOf; dsimp only; cases ht : acc.acctype <;> first | exact absurd ht hdata | decide
        have hrw : (accessOf acc aligned).read = true ∨ (accessOf acc aligned).write = true := by
          unfold accessOf
          rcases hrw_acc with h | h <;> simp [h]
        have hmem_eq : memOf {u with mem := m_ref} = memOf {s with mem := m_ref} := rfl
        have halt_sm : alt ∈ (translate c (memOf {s with mem := m_ref}) (accessOf acc aligned) va).alts := by rw [← hmem_eq]; exact halt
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
      ⟨rfl, hctrl, hdis, hregs', hinv'⟩ hside_k
    have httw_s : TTWWritesInWalk s dp := by
      rw [← hnp]
      exact ttwWritesInWalk_of_takenMem hinv hcfg_same httw_p
    have hcls_s : ClsTouchesEl0 s dp := by
      rw [← hnp]; exact hcls_p
    refine ⟨⟨?_, ?_⟩, ?_, fun _ => h2.2.2 (oel0_idle ⟨hctrl, hdis, hregs', hinv'⟩)⟩
    · rw [hntot]; exact clsTouchesEl0_append hcls_s (by rw [← hnf]; exact h2.1.1)
    · rw [hntot]; exact ttwWritesInWalk_append httw_s (by rw [← hnf]; exact h2.1.2)
    · intro b v hv
      rw [hntot, replayWrites_append, ← hnf]
      exact h2.2.1 b v hv

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
