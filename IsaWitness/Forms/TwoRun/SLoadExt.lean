/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SLdp

/-!
# `Forms.TwoRun.SLoadExt`: state-invariant two-run rules for remaining GPR loads (D1760 B1-WS4)

State-invariant (`SLab`) two-run rules for the 11 remaining GPR load forms beyond `Ldr*ImmU` and
`LdpOffset`:
* Unscaled-offset single loads (`Ldur`, `Ldurb`, `Ldurh`, `Ldursb`, `Ldursh`, `Ldursw`) via
  `swbLoad_decode_pair_at_ns`.
* Pre/post-index single loads with writeback (`LdrImmPre`, `LdrImmPost`) via
  `swbLoad_decode_pair_at_ns`.
* Pre/post-index load-pair with writeback (`LdpPre`, `LdpPost`) via `spairLoad_decode_pair_at_ns`.
* Signed-word load-pair (`LdpswOffset`) via `sldpswOffset_decode_pair_at_ns` (two 4-byte reads).

Writeback (`wbTail`) writes a public value (`base + offset`, or public `Undef.bits 64` when
`wbU = true`) to `Rn` / `SP_EL0`, preserving the post-load `SLab` with zero extra register drops.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Prog Loc Call Agree Form FormData Undef
  State UserReady Exc btiFault featureAt Ctx Atom)
open IsaWitness.ModelIface LdstKit Regime BtiStep Mem Forms.AddSubShift
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

variable [A : Facts] {er : Event → Event}

omit A in
private theorem xFp_or_misses (R : BitVec 5) (l : Loc) :
    l ∈ xFp R ∨ ∀ w ∈ xFp R, w.overlaps l = false := by
  unfold xFp
  split
  · rename_i hlt
    by_cases heq : l = Loc.gpr ⟨R.toNat, hlt⟩
    · exact Or.inl (by simp [heq])
    · refine Or.inr (fun w hw => ?_)
      simp only [List.mem_singleton] at hw; subst hw
      cases h : (Loc.gpr ⟨R.toNat, hlt⟩).overlaps l
      · rfl
      · exfalso
        rcases overlaps_eq h with he | ⟨_, he, _⟩ | ⟨_, he, _⟩
        · exact heq he.symm
        · cases he
        · cases he
  · exact Or.inr (fun _ hw => by cases hw)

omit A in
private theorem spFp_or_misses (l : Loc) :
    l ∈ spFp ∨ ∀ w ∈ spFp, w.overlaps l = false := by
  by_cases heq : l = Loc.field .SP_EL0
  · exact Or.inl (by simp [spFp, heq])
  · refine Or.inr (fun w hw => ?_)
    simp only [spFp, List.mem_singleton] at hw; subst hw
    cases h : (Loc.field .SP_EL0).overlaps l
    · rfl
    · exfalso
      rcases overlaps_eq h with he | ⟨_, he, _⟩ | ⟨_, he, _⟩
      · exact heq he.symm
      · cases he
      · cases he

omit A in
private theorem spFp_misses_bti :
    ∀ w ∈ spFp, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false := by
  decide

omit A in
private theorem xFp_agree_const (R : BitVec 5) (v : BitVec 64) (r r' : Regs) :
    Agree (xFp R) (writeX64 R v r) (writeX64 R v r') := by
  intro l hl
  unfold xFp at hl
  split at hl
  · rename_i hlt
    simp only [List.mem_singleton] at hl; subst hl
    have hne : ¬ R.toNat = 31 := by omega
    simp only [Loc.copy, writeX64, hne, ↓reduceIte]
    congr 1
    have hget : (r.gpr.setIfInBounds R.toNat v)[(⟨R.toNat, hlt⟩ : Fin 31)] = v := by
      simp
    have hset : ((r'.gpr.setIfInBounds R.toNat v).set R.toNat v (by omega)) =
        r'.gpr.setIfInBounds R.toNat v := by
      ext i hi
      by_cases hij : R.toNat = i
      · subst hij; simp
      · simp [Vector.getElem_set_ne, hij]
    rw [hget, hset]
  · cases hl

omit A in
private theorem spFp_agree_const (v : BitVec 64) (r r' : Regs) :
    Agree spFp { r with SP_EL0 := v } { r' with SP_EL0 := v } := by
  intro l hl
  simp only [spFp, List.mem_singleton] at hl; subst hl
  rfl

omit A in
private theorem spairE_raise_ext {S S' : SLab} {E : State → State → Prop}
    (hE : ∀ t t', SLow S t t' → E t t')
    {f : State → Model.exception} (hf : ∀ s s', SLow S s s' → f s = f s') :
    SProgPairE er S E S' (.raise f) (.raise f) := by
  intro s s' h
  show SResRelE er E S' (fun _ _ => True) s s'
    (.error (Error.User (f s)) s) (.error (Error.User (f s')) s')
  exact ⟨by rw [hf s s' h], ⟨[], [], by simp, by simp, rfl⟩, hE s s' h⟩

omit A in
private theorem bigEnd_agree_ns_ext {r r' : Model.Regs} (h : Agree sysReadsNs r r') :
    bigEnd r = bigEnd r' := by
  have e := sysEq_nsZ h
  have h1 : bigEnd (nsZ r) = bigEnd (nsZ r') := by
    simp [bigEnd, sctlr0, hostAt_agree e, e.b64 .SCTLR_EL1 (by decide),
      e.b64 .SCTLR_EL2 (by decide)]
  exact h1

omit A in
private theorem spairE_bigEndProg_ns_ext {S S' : SLab} {E : State → State → Prop}
    (hocc : SInvOccIndep S.sinv) (hE : ∀ t t', SLow S t t' → E t t')
    (hsys : ∀ l ∈ sysReadsNs, l ∈ S.lab.pub) {k₁ k₂ : Bool → Prog}
    (hk : ∀ be, SProgPairE er S E S' (k₁ be) (k₂ be)) :
    SProgPairE er S E S' (bigEndProg k₁) (bigEndProg k₂) := by
  have hS : ∀ {s s' : State}, SLow S s s' → Agree sysReadsNs s.regs s'.regs :=
    fun h => fun l hl => h.1.regs l (hsys l hl)
  unfold bigEndProg
  exact spairE_bump hocc hE
    (spairE_skip hocc hE (fun s s' h => by rw [regime0Sites_agree_ns (hS h)])
      (spairE_bump hocc hE
        (spairE_peek (V := Eq) (fun s s' h => bigEnd_agree_ns_ext (hS h))
          (fun be _ h => h ▸ hk be))))

private theorem spairE_setPair_ext {S S' : SLab} {E : State → State → Prop}
    (dsz : Nat) (signed rtU : Bool) (Rt Rt2 : BitVec 5)
    (d₁ d₂ d₁' d₂' : BitVec dsz) {k₁ k₂ : Prog}
    (hocc : SInvOccIndep S.sinv) (hE : ∀ t t', SLow S t t' → E t t')
    (hinv1 : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt v r))
    (hinv2 : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt2 v r))
    (hsinv1 : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt v s.regs })
    (hsinv2 : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt2 v s.regs })
    (hundef : SUndefPair er S)
    (hk : SProgPairE er ((S.drop (xFp Rt)).drop (xFp Rt2)) E S' k₁ k₂) :
    SProgPairE er S E S'
      (setPair dsz signed rtU Rt Rt2 d₁ d₂ k₁)
      (setPair dsz signed rtU Rt Rt2 d₁' d₂' k₂) := by
  have hdrop : ∀ (T : SLab) (R : BitVec 5) (v₁ v₂ : BitVec 64)
      (hi : ∀ v r, T.lab.inv r → T.lab.inv (writeX64 R v r))
      (hsi : ∀ v s, T.sinv s → T.sinv { s with regs := writeX64 R v s.regs })
      (p q : Prog),
      SProgPairE er (T.drop (xFp R)) E S' p q →
      SProgPairE er T E S' (setX R v₁ p) (setX R v₂ q) := fun T R v₁ v₂ hi hsi p q hp =>
    spairE_setRegs (M := T.drop (xFp R))
      (slow_setRegs (fun _ => x_frames R v₁) (fun _ => x_frames R v₂)
        (fun l hl => mem_drop hl) (fun _ h => h)
        (fun s h => hi v₁ s.regs h) (fun s h => hi v₂ s.regs h)
        (fun s h => hsi v₁ s h) (fun s h => hsi v₂ s h)) hp
  unfold setPair
  cases rtU
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hdrop S Rt _ _ hinv1 hsinv1 _ _ (hdrop (S.drop (xFp Rt)) Rt2 _ _ hinv2 hsinv2 _ _ hk)
  · simp only [↓reduceIte]
    refine spairE_choose hocc hE (fun l s s' h => hundef _ l s s' h) fun v =>
      spairE_choose hocc hE (fun l s s' h => hundef _ l s s' h) fun u2 => ?_
    exact hdrop S Rt _ _ hinv1 hsinv1 _ _ (hdrop (S.drop (xFp Rt)) Rt2 _ _ hinv2 hsinv2 _ _ hk)

private theorem spairE_setBase {M S' : SLab} {E : State → State → Prop}
    (Rn : BitVec 5) (v : BitVec 64) {k₁ k₂ : Prog}
    (hinvBase : ∀ w r, M.lab.inv r →
      M.lab.inv (if Rn.toNat = 31 then { r with SP_EL0 := w } else writeX64 Rn w r))
    (hsinvBase : ∀ w s, M.sinv s →
      M.sinv { s with regs :=
        if Rn.toNat = 31 then { s.regs with SP_EL0 := w } else writeX64 Rn w s.regs })
    (hk : SProgPairE er M E S' k₁ k₂) :
    SProgPairE er M E S' (setBase Rn v k₁) (setBase Rn v k₂) := by
  unfold setBase
  split
  · rename_i h31
    refine spairE_setRegs (M := M)
      (slow_setRegs_pub (fun _ => sp_frames v) (fun _ => sp_frames v)
        (fun s s' _ => spFp_agree_const v s.regs s'.regs)
        (fun l hl => (spFp_or_misses l).imp id (fun h => ⟨hl, h⟩))
        (fun _ h => h)
        (fun s h => by simpa [h31] using hinvBase v s.regs h)
        (fun s h => by simpa [h31] using hinvBase v s.regs h)
        (fun s h => by simpa [h31] using hsinvBase v s h)
        (fun s h => by simpa [h31] using hsinvBase v s h)) hk
  · rename_i hne
    refine spairE_setRegs (M := M)
      (slow_setRegs_pub (fun _ => x_frames Rn v) (fun _ => x_frames Rn v)
        (fun s s' _ => xFp_agree_const Rn v s.regs s'.regs)
        (fun l hl => (xFp_or_misses Rn l).imp id (fun h => ⟨hl, h⟩))
        (fun _ h => h)
        (fun s h => by simpa [hne] using hinvBase v s.regs h)
        (fun s h => by simpa [hne] using hinvBase v s.regs h)
        (fun s h => by simpa [hne] using hsinvBase v s h)
        (fun s h => by simpa [hne] using hsinvBase v s h)) hk

private theorem spairE_wbTail_ns {M : SLab} {E : State → State → Prop}
    (Rn : BitVec 5) (wb wbU : Bool) (a : BitVec 64)
    (hocc : SInvOccIndep M.sinv) (hE : ∀ t t', SLow M t t' → E t t')
    (hsys : ∀ l ∈ sysReadsNs, l ∈ M.lab.pub) (hspe : SpeIdle M)
    (hinvS : ∀ r, M.lab.inv r → M.lab.inv (speGPR r))
    (hsinvS : ∀ s, M.sinv s → Register.SPESampleInFlight.get s.regs = true →
      M.sinv { s with regs := speGPR s.regs })
    (hinvBase : ∀ w r, M.lab.inv r →
      M.lab.inv (if Rn.toNat = 31 then { r with SP_EL0 := w } else writeX64 Rn w r))
    (hsinvBase : ∀ w s, M.sinv s →
      M.sinv { s with regs :=
        if Rn.toNat = 31 then { s.regs with SP_EL0 := w } else writeX64 Rn w s.regs })
    (hundefM : wb = true → wbU = true → SUndefPair er M) :
    SProgPairE er M E M (wbTail Rn wb wbU a) (wbTail Rn wb wbU a) := by
  have hsp : SProgPairE er M E M speTail speTail :=
    spairE_speTail_ns hsys hspe hinvS hsinvS
  unfold wbTail
  cases wb
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hsp
  · simp only [↓reduceIte]
    cases wbU
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact spairE_setBase Rn a hinvBase hsinvBase hsp
    · simp only [↓reduceIte]
      refine spairE_choose hocc hE (fun l s s' h => hundefM rfl rfl _ l s s' h) fun v => ?_
      exact spairE_setBase Rn (Model.BitVec.castWidth v) hinvBase hsinvBase hsp

/-- Call-scoped state-invariant rule for `LdstKit.loadProg` (covering unscaled-offset and
pre/post-index GPR loads), dropping `xFp Rt` and preserving `Rn`/`SP_EL0` across writeback. -/
theorem spairE_loadProg_at_ns {S : SLab} {E : State → State → Prop}
    (l1 l2 dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (post wb wbU tc : Bool)
    (hocc : SInvOccIndep S.sinv) (hE : ∀ t t', SLow S t t' → E t t')
    (hEm : ∀ t t', SLow (S.drop (xFp Rt)) t t' → E t t')
    (hsys : ∀ l ∈ sysReadsNs, l ∈ S.lab.pub) (hspe : SpeIdle S)
    (hRn : ∀ s s' : State, Low S.lab s s' → rd64 Rn s.regs = rd64 Rn s'.regs)
    (hinvX : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt v r))
    (hinvS : ∀ r, S.lab.inv r → S.lab.inv (speGPR r))
    (hinvBase : ∀ w r, S.lab.inv r →
      S.lab.inv (if Rn.toNat = 31 then { r with SP_EL0 := w } else writeX64 Rn w r))
    (hsinvX : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt v s.regs })
    (hsinvS : ∀ s, S.sinv s → Register.SPESampleInFlight.get s.regs = true →
      S.sinv { s with regs := speGPR s.regs })
    (hsinvBase : ∀ w s, S.sinv s →
      S.sinv { s with regs :=
        if Rn.toNat = 31 then { s.regs with SP_EL0 := w } else writeX64 Rn w s.regs })
    (hread : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false tc D r) →
      ∀ s s' : State, SLow S s s' →
        va = (let b := if Rn.toNat = 31 then s.regs.SP_EL0 else rd64 Rn s.regs
              if post then b else b + offset) →
        SPairAtE er E S (fun _ _ => True)
          (Std.Call.mem (Std.Mem.Call.read va (dbytes dsz) acc)).run
          (Std.Call.mem (Std.Mem.Call.read va (dbytes dsz) acc)).run s s')
    (hexc : SPairM er S S S Eq
      (Std.Call.exc Exc.spAlignmentFault).run (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair er S)
    (hundefM : wb = true → wbU = true → SUndefPair er (S.drop (xFp Rt))) :
    SProgPairE er S E (S.drop (xFp Rt))
      (loadProg l1 l2 dsz regsize signed Rn Rt offset post wb wbU tc)
      (loadProg l1 l2 dsz regsize signed Rn Rt offset post wb wbU tc) := by
  have hS : ∀ {s s' : State}, SLow S s s' → Agree sysReadsNs s.regs s'.regs :=
    fun h => fun l hl => h.1.regs l (hsys l hl)
  have hnoGpr : ∀ l ∈ sysReadsNs, ∀ i, l ≠ Loc.gpr i := fun l hl i e => by
    subst e; exact absurd hl (by revert i; decide)
  have hsysDrop : ∀ l ∈ sysReadsNs, l ∈ (S.drop (xFp Rt)).lab.pub := by
    intro l hl
    simp only [SLab.drop, Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true]
    exact ⟨hsys l hl, xFp_misses (hnoGpr l hl)⟩
  let body (base : BitVec 64) (acc : AccessDescriptor) : Prog :=
    .call (fun _ => Std.Call.mem
        (Std.Mem.Call.read (if post then base else base + offset) (dbytes dsz) acc))
      fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d))
        (wbTail Rn wb wbU (base + offset))
  have hbody : ∀ (base : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false tc D r) →
      ∀ s s' : State, SLow S s s' →
        base = (if Rn.toNat = 31 then s.regs.SP_EL0 else rd64 Rn s.regs) →
        SPairAtE er E (S.drop (xFp Rt)) (fun _ _ => True)
          (body base acc).run (body base acc).run s s' := by
    intro base acc hacc s s' hs hbase
    show SPairAtE er E (S.drop (xFp Rt)) (fun _ _ => True)
      (do let d ← (Std.Call.mem (Std.Mem.Call.read (if post then base else base + offset)
            (dbytes dsz) acc)).run
          (setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d))
            (wbTail Rn wb wbU (base + offset))).run)
      (do let d ← (Std.Call.mem (Std.Mem.Call.read (if post then base else base + offset)
            (dbytes dsz) acc)).run
          (setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d))
            (wbTail Rn wb wbU (base + offset))).run) s s'
    exact SPairAtE.bind
      (hread (if post then base else base + offset) acc hacc s s' hs (by rw [hbase]))
      (fun d₁ d₂ t₁ t₂ _ ht =>
        spairE_setRegs (M := S.drop (xFp Rt))
          (slow_setRegs (fun _ => x_frames Rt _) (fun _ => x_frames Rt _)
            (fun l hl => mem_drop hl) (fun _ h => h)
            (fun u hu => hinvX _ u.regs hu) (fun u hu => hinvX _ u.regs hu)
            (fun u hu => hsinvX _ u hu) (fun u hu => hsinvX _ u hu))
          (spairE_wbTail_ns Rn wb wbU (base + offset) hocc hEm hsysDrop (hspe.drop _)
            hinvS hsinvS hinvBase hsinvBase hundefM)
          t₁ t₂ ht)
  unfold loadProg
  refine spairE_bump hocc hE (spairE_bump hocc hE ?_)
  unfold accGPRProg
  refine spairE_choose hocc hE (fun l s s' h => hundef _ l s s' h) fun D =>
    spairE_skip hocc hE (fun s s' h => accSites_agree_ns (hS h))
      (spairE_peek
        (V := fun a b => a = b ∧ ∃ r, a = accGPR0 .MemOp_LOAD false false tc D r)
        (fun s s' h => ⟨accGPR0_agree_ns (hS h) _ _ _ D, s.regs, rfl⟩)
        (fun acc _ ⟨e, r, hacc⟩ => ?_))
  subst e
  have hacc' : ∃ D r, acc = accGPR0 .MemOp_LOAD false false tc D r := ⟨D, r, hacc⟩
  change SProgPairE er S E (S.drop (xFp Rt))
    (baseProg Rn fun base => body base acc) (baseProg Rn fun base => body base acc)
  unfold baseProg
  split
  · rename_i hsp
    unfold spCheckProg
    have hp : SProgPairE er S E (S.drop (xFp Rt))
        (.peek (fun r => r.SP_EL0) fun base => body base acc)
        (.peek (fun r => r.SP_EL0) fun base => body base acc) :=
      spairE_peek_eq (fun a b h => sp_agree_ns (hS h))
        (fun a b hab => hbody a.regs.SP_EL0 acc hacc' a b hab (by simp [hsp]))
    exact spairE_bump hocc hE (spairE_skip hocc hE
      (fun a b h => by rw [regime0Sites_agree_ns (hS h)])
      (spairE_test (fun a b h => spBad_agree_ns (hS h))
        (spairE_call (V := Eq)
          (fun a b h => SPairAtE.ofSPairAt hE (hexc a b h)) fun _ _ _ => hp) hp))
  · rename_i hsp
    exact spairE_peek_eq (fun a b h => hRn a b h.1)
      (fun a b hab => hbody (rd64 Rn a.regs) acc hacc' a b hab (by simp [hsp]))

/-- Generic call-scoped state-invariant decoder rule for single GPR loads in `EodCases` /
`wbOverlapLD` / `loadProg` form (covers `Ldur`, `Ldurb`, `Ldurh`, `Ldursb`, `Ldursh`, `Ldursw`,
`LdrImmPre`, `LdrImmPost`). -/
theorem swbLoad_decode_pair_at_ns {f : Form} (d : FormData f) (hl : d.lawful = false)
    (hstep : d.Step) (D : Bool → d.Fields → Prog) (ks : List Nat)
    (hc : d.cases = EodCases.cases D f.seeIndex ks)
    (l1 l2 : Nat) (dsz regsz : d.Fields → Nat) (signed post : Bool)
    (Rn Rt : d.Fields → BitVec 5) (offset : d.Fields → BitVec 64)
    (overlap tc : d.Fields → Bool) (wbOf wbUOf : Bool → Bool)
    (hD : ∀ b x, D b x = wbOverlapLD b (overlap x) (fun wb wbU =>
      loadProg l1 l2 (dsz x) (regsz x) signed (Rn x) (Rt x) (offset x) post
        (wbOf wb) (wbUOf wbU) (tc x)))
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop} {Err : State → State → Prop}
    (real : Type) [SailReal real] (x : d.Fields)
    (hErr : ∀ t t', SLow ⟨aluLab pub pubMem, sinv⟩ t t' → Err t t')
    (hErrM : ∀ t t', SLow ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp (Rt x))) t t' → Err t t')
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hspe : SpeIdle ⟨aluLab pub pubMem, sinv⟩)
    (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set f.seeIndex s.regs })
    (hsinvS : ∀ s, sinv s → Register.SPESampleInFlight.get s.regs = true →
      sinv { s with regs := speGPR s.regs })
    (hread : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false (tc x) D r) →
      ∀ s s' : State, SLow ⟨aluLab pub pubMem, sinv⟩ s s' →
        va = (let b := if (Rn x).toNat = 31 then s.regs.SP_EL0 else rd64 (Rn x) s.regs
              if post then b else b + offset x) →
        SPairAtE er Err ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
          (Std.Call.mem (Std.Mem.Call.read va (dbytes (dsz x)) acc)).run
          (Std.Call.mem (Std.Mem.Call.read va (dbytes (dsz x)) acc)).run s s')
    (hexc : SPairM er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ⟨aluLab pub pubMem, sinv⟩ Eq
      (Std.Call.exc Exc.spAlignmentFault).run (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair er ⟨aluLab pub pubMem, sinv⟩)
    (hundefM : ∀ wb wbU, wbOf wb = true → wbUOf wbU = true →
      SUndefPair er ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp (Rt x))))
    (hRn : ∀ hn : (Rn x).toNat < 31, Loc.gpr ⟨(Rn x).toNat, hn⟩ ∈ pub)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := writeX64 (Rt x) v s.regs })
    (hsinvBase : ∀ w s, sinv s →
      sinv { s with regs :=
        if (Rn x).toNat = 31 then { s.regs with SP_EL0 := w } else writeX64 (Rn x) w s.regs })
    (pc : Int) {s s' : State} (hu : UserReady f s) (hu' : UserReady f s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAtE er Err ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp (Rt x))) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  let S : SLab := ⟨aluLab pub pubMem, sinv⟩
  let S' : SLab := S.drop (xFp (Rt x))
  have hxb : ∀ w ∈ xFp (Rt x), ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  have hnb : ∀ w ∈ xFp (Rn x), ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  have hsb : ∀ w ∈ speFp, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false := by decide
  have hinvBase : ∀ w r, S.lab.inv r →
      S.lab.inv (if (Rn x).toNat = 31 then { r with SP_EL0 := w } else writeX64 (Rn x) w r) := by
    intro w r hr
    split
    · exact noBti_frames (sp_frames w) spFp_misses_bti hr
    · exact noBti_frames (x_frames (Rn x) w) hnb hr
  have hbti : featureAt s.regs .FEAT_BTI = featureAt s'.regs .FEAT_BTI :=
    FeatureGate.feature_agree .FEAT_BTI hs.1.regs hf
  let b := featureAt s.regs .FEAT_BTI
  let c := EodCases.caseB D f.seeIndex ks b
  have hcm : c ∈ d.cases := by
    rw [hc]; unfold EodCases.cases; cases hb : b <;> simp [c, hb]
  have hctx : c.ctx.Holds s.regs := by simp [c, EodCases.caseB, Ctx.Holds, Atom.holds, b]
  have hctx' : c.ctx.Holds s'.regs := by simp [c, EodCases.caseB, Ctx.Holds, Atom.holds, b, hbti]
  have hst : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields) (pc : Int)
      (s : State), UserReady f s → c.ctx.Holds s.regs →
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = (c.prog real x).run s := by
    simpa only [FormData.Step, hl, Bool.false_eq_true, ↓reduceIte] using hstep
  have hr₁ := hst c hcm real x pc s hu hctx
  have hr₂ := hst c hcm real x pc s' hu' hctx'
  unfold SPairAtE; rw [hr₁, hr₂]
  have heodW : ∀ {p : Prog}, SProgPairE er S Err S' p p →
      SProgPairE er S Err S' (EodCases.eodW b p) (EodCases.eodW b p) := by
    intro p hp; unfold EodCases.eodW; cases b
    · exact hp
    · intro a b' hab
      show SPairAtE er Err S' (fun _ _ => True)
        (if btiFault a then _ else p.run) (if btiFault b' then _ else p.run) a b'
      rw [hab.1.inv a rfl, hab.1.inv' b' rfl]; exact hp a b' hab
  have hload : ∀ wb wbU, SProgPairE er S Err S'
      (loadProg l1 l2 (dsz x) (regsz x) signed (Rn x) (Rt x) (offset x) post
        (wbOf wb) (wbUOf wbU) (tc x))
      (loadProg l1 l2 (dsz x) (regsz x) signed (Rn x) (Rt x) (offset x) post
        (wbOf wb) (wbUOf wbU) (tc x)) := fun wb wbU =>
    spairE_loadProg_at_ns l1 l2 (dsz x) (regsz x) signed (Rn x) (Rt x) (offset x) post
      (wbOf wb) (wbUOf wbU) (tc x) hocc hErr hErrM hsys hspe (rd64_low hRn)
      (fun v _ h => noBti_frames (x_frames _ v) hxb h)
      (fun _ h => noBti_frames spe_frames hsb h) hinvBase
      hsinvX hsinvS hsinvBase hread hexc hundef (hundefM wb wbU)
  have hDpair : SProgPairE er S Err S' (D b x) (D b x) := by
    rw [hD b x]; unfold wbOverlapLD
    split
    · refine spairE_choose hocc hErr (hundef _) fun v => ?_
      cases Model.Int.toNatChecked v with
      | zero => exact heodW (spairE_raise_ext hErr (fun _ _ _ => rfl))
      | succ n =>
        cases n with
        | zero => exact heodW (spairE_raise_ext hErr (fun _ _ _ => rfl))
        | succ m =>
          cases m with
          | zero => exact heodW (hload true true)
          | succ _ => exact heodW (hload false false)
    · exact heodW (hload true false)
  have hsee : ∀ a b', SLow S a b' →
      SLow S { a with regs := Register.SEE.set f.seeIndex a.regs }
             { b' with regs := Register.SEE.set f.seeIndex b'.regs } :=
    slow_setRegs_pub (fun _ => BtiStep.see_frames f.seeIndex)
      (fun _ => BtiStep.see_frames f.seeIndex)
      (fun a b' _ => BtiStep.see_agree f.seeIndex a.regs b'.regs)
      (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
      (fun _ h => h)
      (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
      (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
      hsinvSee hsinvSee
  dsimp only [c, EodCases.caseB, decodePrefix]
  exact spairE_setRegs hsee (spairE_bumps hocc hErr ks hDpair) s s' hs

/-- Call-scoped state-invariant rule for `LdstKit.pairLoadProg` with `signed = false` and arbitrary
`post`, `wb`, `wbU`, `rtU` (covers `LdpPre` and `LdpPost`). -/
theorem spairE_pairLoadProg_wb_at_ns {S : SLab} {E : State → State → Prop}
    (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc : Bool)
    (hocc : SInvOccIndep S.sinv) (hE : ∀ t t', SLow S t t' → E t t')
    (hEm : ∀ t t', SLow ((S.drop (xFp Rt)).drop (xFp Rt2)) t t' → E t t')
    (hsys : ∀ l ∈ sysReadsNs, l ∈ S.lab.pub) (hspe : SpeIdle S)
    (hlse : ∀ s, S.sinv s → featureAt s.regs .FEAT_LSE2 = true)
    (hRn : ∀ s s', Low S.lab s s' → rd64 Rn s.regs = rd64 Rn s'.regs)
    (hinv1 : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt v r))
    (hinv2 : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt2 v r))
    (hinvS : ∀ r, S.lab.inv r → S.lab.inv (speGPR r))
    (hinvBase : ∀ w r, S.lab.inv r →
      S.lab.inv (if Rn.toNat = 31 then { r with SP_EL0 := w } else writeX64 Rn w r))
    (hsinv1 : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt v s.regs })
    (hsinv2 : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt2 v s.regs })
    (hsinvS : ∀ s, S.sinv s → Register.SPESampleInFlight.get s.regs = true →
      S.sinv { s with regs := speGPR s.regs })
    (hsinvBase : ∀ w s, S.sinv s →
      S.sinv { s with regs :=
        if Rn.toNat = 31 then { s.regs with SP_EL0 := w } else writeX64 Rn w s.regs })
    (hreadP : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false tc D r) →
      ∀ s s' : State, SLow S s s' →
        va = (let b := if Rn.toNat = 31 then s.regs.SP_EL0 else rd64 Rn s.regs
              if !post then b + offset else b) →
        SPairAtE er E S (fun _ _ => True)
          (Std.Call.mem (Std.Mem.Call.readP va (pbytes2 dsz) acc true)).run
          (Std.Call.mem (Std.Mem.Call.readP va (pbytes2 dsz) acc true)).run s s')
    (hexc : SPairM er S S S Eq
      (Std.Call.exc Exc.spAlignmentFault).run (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair er S)
    (hundefM : wb = true → wbU = true → SUndefPair er ((S.drop (xFp Rt)).drop (xFp Rt2))) :
    SProgPairE er S E ((S.drop (xFp Rt)).drop (xFp Rt2))
      (pairLoadProg dsz false Rn Rt Rt2 offset post wb wbU rtU tc)
      (pairLoadProg dsz false Rn Rt Rt2 offset post wb wbU rtU tc) := by
  have hS : ∀ {s s' : State}, SLow S s s' → Agree sysReadsNs s.regs s'.regs :=
    fun h => fun l hl => h.1.regs l (hsys l hl)
  have hnoGpr : ∀ l ∈ sysReadsNs, ∀ i, l ≠ Loc.gpr i := fun l hl i e => by
    subst e; exact absurd hl (by revert i; decide)
  have hsysDrop : ∀ l ∈ sysReadsNs, l ∈ ((S.drop (xFp Rt)).drop (xFp Rt2)).lab.pub := by
    intro l hl
    simp only [SLab.drop, Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true]
    exact ⟨⟨hsys l hl, xFp_misses (hnoGpr l hl)⟩, xFp_misses (hnoGpr l hl)⟩
  let body (base : BitVec 64) (acc : AccessDescriptor) : Prog :=
    Prog.test (fun s => featureAt s.regs .FEAT_LSE2 && !false)
      (.call (fun _ => Std.Call.mem
          (Std.Mem.Call.readP (if (!post) = true then base + offset else base)
            (pbytes2 dsz) acc true))
        fun full => bigEndProg fun be =>
          setPair dsz false rtU Rt Rt2
            (halves dsz be (Model.BitVec.castWidth full)).fst
            (halves dsz be (Model.BitVec.castWidth full)).snd
            (wbTail Rn wb wbU (base + offset)))
      (.call (fun _ => Std.Call.mem
          (Std.Mem.Call.read (Model.BitVec.addInt
            (if (!post) = true then base + offset else base) 0) (pbytes dsz) acc))
        fun d1 => .call (fun _ => Std.Call.mem
          (Std.Mem.Call.read (Model.BitVec.addInt
            (if (!post) = true then base + offset else base) (↑(pbytes dsz) : Int))
            (pbytes dsz) acc))
          fun d2 => setPair dsz false rtU Rt Rt2
            (Model.BitVec.castWidth (n := dsz / 8 * 8) (Model.BitVec.castWidth d1))
            (Model.BitVec.castWidth (n := dsz / 8 * 8) (Model.BitVec.castWidth d2))
            (wbTail Rn wb wbU (base + offset)))
  have hbody : ∀ (base : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false tc D r) →
      ∀ s s' : State, SLow S s s' →
        base = (if Rn.toNat = 31 then s.regs.SP_EL0 else rd64 Rn s.regs) →
        SPairAtE er E ((S.drop (xFp Rt)).drop (xFp Rt2)) (fun _ _ => True)
          (body base acc).run (body base acc).run s s' := by
    intro base acc hacc s s' hs hbase
    show SPairAtE er E _ _
      (if (featureAt s.regs .FEAT_LSE2 && !false) = true then _ else _)
      (if (featureAt s'.regs .FEAT_LSE2 && !false) = true then _ else _) s s'
    rw [hlse s hs.2.1, hlse s' hs.2.2]
    simp only [Bool.not_false, Bool.and_true, ↓reduceIte]
    show SPairAtE er E ((S.drop (xFp Rt)).drop (xFp Rt2)) (fun _ _ => True)
      (do let full ← (Std.Call.mem (Std.Mem.Call.readP
            (if (!post) = true then base + offset else base) (pbytes2 dsz) acc true)).run
          (bigEndProg fun be =>
            setPair dsz false rtU Rt Rt2
              (halves dsz be (Model.BitVec.castWidth full)).fst
              (halves dsz be (Model.BitVec.castWidth full)).snd
              (wbTail Rn wb wbU (base + offset))).run)
      (do let full ← (Std.Call.mem (Std.Mem.Call.readP
            (if (!post) = true then base + offset else base) (pbytes2 dsz) acc true)).run
          (bigEndProg fun be =>
            setPair dsz false rtU Rt Rt2
              (halves dsz be (Model.BitVec.castWidth full)).fst
              (halves dsz be (Model.BitVec.castWidth full)).snd
              (wbTail Rn wb wbU (base + offset))).run) s s'
    exact SPairAtE.bind
      (hreadP (if (!post) = true then base + offset else base) acc hacc s s' hs
        (by rw [hbase]))
      (fun full₁ full₂ t₁ t₂ _ ht =>
        spairE_bigEndProg_ns_ext hocc hE hsys (fun be =>
          spairE_setPair_ext dsz false rtU Rt Rt2 _ _ _ _ hocc hE hinv1 hinv2 hsinv1 hsinv2 hundef
            (spairE_wbTail_ns Rn wb wbU (base + offset) hocc hEm hsysDrop ((hspe.drop _).drop _)
              hinvS hsinvS hinvBase hsinvBase hundefM)) t₁ t₂ ht)
  unfold pairLoadProg
  refine spairE_bump hocc hE (spairE_bump hocc hE (spairE_bump hocc hE ?_))
  unfold accGPRProg
  refine spairE_choose hocc hE (fun l s s' h => hundef _ l s s' h) fun D =>
    spairE_skip hocc hE (fun s s' h => accSites_agree_ns (hS h))
      (spairE_peek
        (V := fun a b => a = b ∧ ∃ r, a = accGPR0 .MemOp_LOAD false false tc D r)
        (fun s s' h => ⟨accGPR0_agree_ns (hS h) _ _ _ D, s.regs, rfl⟩)
        (fun acc _ ⟨e, r, hacc⟩ => ?_))
  subst e
  have hacc' : ∃ D r, acc = accGPR0 .MemOp_LOAD false false tc D r := ⟨D, r, hacc⟩
  change SProgPairE er S E ((S.drop (xFp Rt)).drop (xFp Rt2))
    (baseProg Rn fun base => body base acc) (baseProg Rn fun base => body base acc)
  unfold baseProg
  split
  · rename_i hsp
    unfold spCheckProg
    have hp : SProgPairE er S E ((S.drop (xFp Rt)).drop (xFp Rt2))
        (.peek (fun r => r.SP_EL0) fun base => body base acc)
        (.peek (fun r => r.SP_EL0) fun base => body base acc) :=
      spairE_peek_eq (fun a b h => sp_agree_ns (hS h))
        (fun a b hab => hbody a.regs.SP_EL0 acc hacc' a b hab (by simp [hsp]))
    exact spairE_bump hocc hE (spairE_skip hocc hE
      (fun a b h => by rw [regime0Sites_agree_ns (hS h)])
      (spairE_test (fun a b h => spBad_agree_ns (hS h))
        (spairE_call (V := Eq)
          (fun a b h => SPairAtE.ofSPairAt hE (hexc a b h)) fun _ _ _ => hp) hp))
  · rename_i hsp
    exact spairE_peek_eq (fun a b h => hRn a b h.1)
      (fun a b hab => hbody (rd64 Rn a.regs) acc hacc' a b hab (by simp [hsp]))

/-- Generic call-scoped state-invariant decoder rule for `LdpPre` and `LdpPost`. -/
theorem spairLoad_decode_pair_at_ns {f : Form} (d : FormData f) (hl : d.lawful = false)
    (hstep : d.Step) (D : Bool → d.Fields → Prog)
    (hc : d.cases = EodCases.cases D f.seeIndex [])
    (dsz : d.Fields → Nat) (Rn Rt Rt2 : d.Fields → BitVec 5)
    (offset : d.Fields → BitVec 64) (ovWB ovLDP tc : d.Fields → Bool) (post wb0 : Bool)
    (hD : ∀ b x, D b x = pairOverlapLD b (ovWB x) (ovLDP x) wb0 (fun rtU wbU wb =>
      pairLoadProg (dsz x) false (Rn x) (Rt x) (Rt2 x) (offset x) post wb wbU rtU (tc x)))
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop} {Err : State → State → Prop}
    (real : Type) [SailReal real] (x : d.Fields)
    (hErr : ∀ t t', SLow ⟨aluLab pub pubMem, sinv⟩ t t' → Err t t')
    (hErrM : ∀ t t', SLow (((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp (Rt x))).drop
      (xFp (Rt2 x))) t t' → Err t t')
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hspe : SpeIdle ⟨aluLab pub pubMem, sinv⟩)
    (hlse : ∀ s, sinv s → featureAt s.regs .FEAT_LSE2 = true)
    (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set f.seeIndex s.regs })
    (hsinvS : ∀ s, sinv s → Register.SPESampleInFlight.get s.regs = true →
      sinv { s with regs := speGPR s.regs })
    (hreadP : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false (tc x) D r) →
      ∀ s s' : State, SLow ⟨aluLab pub pubMem, sinv⟩ s s' →
        va = (let b := if (Rn x).toNat = 31 then s.regs.SP_EL0 else rd64 (Rn x) s.regs
              if !post then b + offset x else b) →
        SPairAtE er Err ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
          (Std.Call.mem (Std.Mem.Call.readP va (pbytes2 (dsz x)) acc true)).run
          (Std.Call.mem (Std.Mem.Call.readP va (pbytes2 (dsz x)) acc true)).run s s')
    (hexc : SPairM er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ⟨aluLab pub pubMem, sinv⟩ Eq
      (Std.Call.exc Exc.spAlignmentFault).run (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair er ⟨aluLab pub pubMem, sinv⟩)
    (hundefM : SUndefPair er (((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp (Rt x))).drop
      (xFp (Rt2 x))))
    (hRn : ∀ hn : (Rn x).toNat < 31, Loc.gpr ⟨(Rn x).toNat, hn⟩ ∈ pub)
    (hsinv1 : ∀ v s, sinv s → sinv { s with regs := writeX64 (Rt x) v s.regs })
    (hsinv2 : ∀ v s, sinv s → sinv { s with regs := writeX64 (Rt2 x) v s.regs })
    (hsinvBase : ∀ w s, sinv s →
      sinv { s with regs :=
        if (Rn x).toNat = 31 then { s.regs with SP_EL0 := w } else writeX64 (Rn x) w s.regs })
    (pc : Int) {s s' : State} (hu : UserReady f s) (hu' : UserReady f s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAtE er Err
      (((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp (Rt x))).drop (xFp (Rt2 x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  let S : SLab := ⟨aluLab pub pubMem, sinv⟩
  let S' : SLab := (S.drop (xFp (Rt x))).drop (xFp (Rt2 x))
  have hxb1 : ∀ w ∈ xFp (Rt x), ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  have hxb2 : ∀ w ∈ xFp (Rt2 x), ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  have hnb : ∀ w ∈ xFp (Rn x), ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  have hsb : ∀ w ∈ speFp, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false := by decide
  have hinvBase : ∀ w r, S.lab.inv r →
      S.lab.inv (if (Rn x).toNat = 31 then { r with SP_EL0 := w } else writeX64 (Rn x) w r) := by
    intro w r hr; split
    · exact noBti_frames (sp_frames w) spFp_misses_bti hr
    · exact noBti_frames (x_frames (Rn x) w) hnb hr
  have hbti : featureAt s.regs .FEAT_BTI = featureAt s'.regs .FEAT_BTI :=
    FeatureGate.feature_agree .FEAT_BTI hs.1.regs hf
  let b := featureAt s.regs .FEAT_BTI
  let c := EodCases.caseB D f.seeIndex [] b
  have hcm : c ∈ d.cases := by
    rw [hc]; unfold EodCases.cases; cases hb : b <;> simp [c, hb]
  have hctx : c.ctx.Holds s.regs := by simp [c, EodCases.caseB, Ctx.Holds, Atom.holds, b]
  have hctx' : c.ctx.Holds s'.regs := by simp [c, EodCases.caseB, Ctx.Holds, Atom.holds, b, hbti]
  have hst : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields) (pc : Int)
      (s : State), UserReady f s → c.ctx.Holds s.regs →
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = (c.prog real x).run s := by
    simpa only [FormData.Step, hl, Bool.false_eq_true, ↓reduceIte] using hstep
  have hr₁ := hst c hcm real x pc s hu hctx
  have hr₂ := hst c hcm real x pc s' hu' hctx'
  unfold SPairAtE; rw [hr₁, hr₂]
  have heodW : ∀ {p : Prog}, SProgPairE er S Err S' p p →
      SProgPairE er S Err S' (EodCases.eodW b p) (EodCases.eodW b p) := by
    intro p hp; unfold EodCases.eodW; cases b
    · exact hp
    · intro a b' hab
      show SPairAtE er Err S' (fun _ _ => True)
        (if btiFault a then _ else p.run) (if btiFault b' then _ else p.run) a b'
      rw [hab.1.inv a rfl, hab.1.inv' b' rfl]; exact hp a b' hab
  have hldp : ∀ {k : Bool → Prog}, (∀ rtU, SProgPairE er S Err S' (k rtU) (k rtU)) →
      SProgPairE er S Err S' (ldpOverlap b (ovLDP x) k) (ldpOverlap b (ovLDP x) k) := by
    intro k hk; unfold ldpOverlap; split
    · refine spairE_choose hocc hErr (hundef _) fun v => ?_
      cases Model.Int.toNatChecked v with
      | zero => exact heodW (spairE_raise_ext hErr (fun _ _ _ => rfl))
      | succ n =>
        cases n with
        | zero => exact heodW (spairE_raise_ext hErr (fun _ _ _ => rfl))
        | succ _ => exact heodW (hk true)
    · exact heodW (hk false)
  have hpair : ∀ rtU wbU wb, SProgPairE er S Err S'
      (pairLoadProg (dsz x) false (Rn x) (Rt x) (Rt2 x) (offset x) post wb wbU rtU (tc x))
      (pairLoadProg (dsz x) false (Rn x) (Rt x) (Rt2 x) (offset x) post wb wbU rtU (tc x)) :=
    fun rtU wbU wb =>
      spairE_pairLoadProg_wb_at_ns (dsz x) (Rn x) (Rt x) (Rt2 x) (offset x) post wb wbU rtU (tc x)
        hocc hErr hErrM hsys hspe hlse (rd64_low hRn)
        (fun v _ h => noBti_frames (x_frames _ v) hxb1 h)
        (fun v _ h => noBti_frames (x_frames _ v) hxb2 h)
        (fun _ h => noBti_frames spe_frames hsb h) hinvBase
        hsinv1 hsinv2 hsinvS hsinvBase hreadP hexc hundef (fun _ _ => hundefM)
  have hDpair : SProgPairE er S Err S' (D b x) (D b x) := by
    rw [hD b x]; unfold pairOverlapLD; split
    · refine spairE_choose hocc hErr (hundef _) fun v => ?_
      cases Model.Int.toNatChecked v with
      | zero => exact heodW (spairE_raise_ext hErr (fun _ _ _ => rfl))
      | succ n =>
        cases n with
        | zero => exact heodW (spairE_raise_ext hErr (fun _ _ _ => rfl))
        | succ m =>
          cases m with
          | zero => exact hldp (fun rtU => hpair rtU true wb0)
          | succ _ => exact hldp (fun rtU => hpair rtU false false)
    · exact hldp (fun rtU => hpair rtU false wb0)
  have hsee : ∀ a b', SLow S a b' →
      SLow S { a with regs := Register.SEE.set f.seeIndex a.regs }
             { b' with regs := Register.SEE.set f.seeIndex b'.regs } :=
    slow_setRegs_pub (fun _ => BtiStep.see_frames f.seeIndex)
      (fun _ => BtiStep.see_frames f.seeIndex)
      (fun a b' _ => BtiStep.see_agree f.seeIndex a.regs b'.regs)
      (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
      (fun _ h => h)
      (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
      (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
      hsinvSee hsinvSee
  dsimp only [c, EodCases.caseB, decodePrefix, BtiStep.bumps]
  exact spairE_setRegs hsee hDpair s s' hs

/-- Call-scoped state-invariant rule for `LdstKit.pairLoadProg` (`signed = true`, `post = false`,
`wb = false`, `LdpswOffset`): takes the `else` branch (two 4-byte reads). -/
theorem spairE_pairLoadProg_sw_at_ns {S : SLab} {E : State → State → Prop}
    (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (rtU tc : Bool)
    (hocc : SInvOccIndep S.sinv) (hE : ∀ t t', SLow S t t' → E t t')
    (hsys : ∀ l ∈ sysReadsNs, l ∈ S.lab.pub) (hspe : SpeIdle S)
    (hRn : ∀ s s', Low S.lab s s' → rd64 Rn s.regs = rd64 Rn s'.regs)
    (hinv1 : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt v r))
    (hinv2 : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt2 v r))
    (hinvS : ∀ r, S.lab.inv r → S.lab.inv (speGPR r))
    (hsinv1 : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt v s.regs })
    (hsinv2 : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt2 v s.regs })
    (hsinvS : ∀ s, S.sinv s → Register.SPESampleInFlight.get s.regs = true →
      S.sinv { s with regs := speGPR s.regs })
    (hread12 : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false tc D r) →
      ∀ s s' : State, SLow S s s' →
        va = (if Rn.toNat = 31 then s.regs.SP_EL0 else rd64 Rn s.regs) + offset →
        SPairAtE er E S (fun _ _ => True)
          (do let d1 ← (Std.Call.mem (Std.Mem.Call.read (Model.BitVec.addInt va 0)
                (pbytes dsz) acc)).run
              let d2 ← (Std.Call.mem (
                  Std.Mem.Call.read (Model.BitVec.addInt va (↑(pbytes dsz) : Int))
                (pbytes dsz) acc)).run
              pure (d1, d2))
          (do let d1 ← (Std.Call.mem (Std.Mem.Call.read (Model.BitVec.addInt va 0)
                (pbytes dsz) acc)).run
              let d2 ← (Std.Call.mem (
                  Std.Mem.Call.read (Model.BitVec.addInt va (↑(pbytes dsz) : Int))
                (pbytes dsz) acc)).run
              pure (d1, d2)) s s')
    (hexc : SPairM er S S S Eq
      (Std.Call.exc Exc.spAlignmentFault).run (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair er S) :
    SProgPairE er S E ((S.drop (xFp Rt)).drop (xFp Rt2))
      (pairLoadProg dsz true Rn Rt Rt2 offset false false false rtU tc)
      (pairLoadProg dsz true Rn Rt Rt2 offset false false false rtU tc) := by
  have hS : ∀ {s s' : State}, SLow S s s' → Agree sysReadsNs s.regs s'.regs :=
    fun h => fun l hl => h.1.regs l (hsys l hl)
  have hnoGpr : ∀ l ∈ sysReadsNs, ∀ i, l ≠ Loc.gpr i := fun l hl i e => by
    subst e; exact absurd hl (by revert i; decide)
  have hsysDrop : ∀ l ∈ sysReadsNs, l ∈ ((S.drop (xFp Rt)).drop (xFp Rt2)).lab.pub := by
    intro l hl
    simp only [SLab.drop, Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true]
    exact ⟨⟨hsys l hl, xFp_misses (hnoGpr l hl)⟩, xFp_misses (hnoGpr l hl)⟩
  have hspe' : SProgPairE er ((S.drop (xFp Rt)).drop (xFp Rt2)) E
      ((S.drop (xFp Rt)).drop (xFp Rt2)) speTail speTail :=
    spairE_speTail_ns hsysDrop ((hspe.drop _).drop _) hinvS hsinvS
  let body (base : BitVec 64) (acc : AccessDescriptor) : Prog :=
    Prog.test (fun s => featureAt s.regs .FEAT_LSE2 && !true)
      (.call (fun _ => Std.Call.mem
          (Std.Mem.Call.readP (if (!false) = true then base + offset else base)
            (pbytes2 dsz) acc true))
        fun full => bigEndProg fun be =>
          setPair dsz true rtU Rt Rt2
            (halves dsz be (Model.BitVec.castWidth full)).fst
            (halves dsz be (Model.BitVec.castWidth full)).snd
            (wbTail Rn false false (base + offset)))
      (.call (fun _ => Std.Call.mem
          (Std.Mem.Call.read (Model.BitVec.addInt
            (if (!false) = true then base + offset else base) 0) (pbytes dsz) acc))
        fun d1 => .call (fun _ => Std.Call.mem
          (Std.Mem.Call.read (Model.BitVec.addInt
            (if (!false) = true then base + offset else base) (↑(pbytes dsz) : Int))
            (pbytes dsz) acc))
          fun d2 => setPair dsz true rtU Rt Rt2
            (Model.BitVec.castWidth (n := dsz / 8 * 8) (Model.BitVec.castWidth d1))
            (Model.BitVec.castWidth (n := dsz / 8 * 8) (Model.BitVec.castWidth d2))
            (wbTail Rn false false (base + offset)))
  have hbody : ∀ (base : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false tc D r) →
      ∀ s s' : State, SLow S s s' →
        base = (if Rn.toNat = 31 then s.regs.SP_EL0 else rd64 Rn s.regs) →
        SPairAtE er E ((S.drop (xFp Rt)).drop (xFp Rt2)) (fun _ _ => True)
          (body base acc).run (body base acc).run s s' := by
    intro base acc hacc s s' hs hbase
    show SPairAtE er E _ _
      (if (featureAt s.regs .FEAT_LSE2 && !true) = true then _ else _)
      (if (featureAt s'.regs .FEAT_LSE2 && !true) = true then _ else _) s s'
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hassoc : ∀ (c1 c2 : SailM (BitVec (pbytes dsz * 8)))
        (k : BitVec (pbytes dsz * 8) → BitVec (pbytes dsz * 8) → SailM Unit),
        (do let d1 ← c1; let d2 ← c2; k d1 d2) =
        (do let p ← (do let d1 ← c1; let d2 ← c2; pure (d1, d2)); k p.1 p.2) := by
      intro c1 c2 k; funext u
      simp only [Bind.bind, Pure.pure, EStateM.bind, EStateM.pure]
      cases c1 u with
      | ok a u1 => dsimp only; cases c2 u1 <;> rfl
      | error e u1 => rfl
    show SPairAtE er E ((S.drop (xFp Rt)).drop (xFp Rt2)) (fun _ _ => True)
      (do let d1 ← (Std.Call.mem (Std.Mem.Call.read (Model.BitVec.addInt (base + offset) 0)
            (pbytes dsz) acc)).run
          let d2 ← (Std.Call.mem (Std.Mem.Call.read
            (Model.BitVec.addInt (base + offset) (↑(pbytes dsz) : Int)) (pbytes dsz) acc)).run
          (setPair dsz true rtU Rt Rt2
            (Model.BitVec.castWidth (n := dsz / 8 * 8) (Model.BitVec.castWidth d1))
            (Model.BitVec.castWidth (n := dsz / 8 * 8) (Model.BitVec.castWidth d2))
            (wbTail Rn false false (base + offset))).run)
      (do let d1 ← (Std.Call.mem (Std.Mem.Call.read (Model.BitVec.addInt (base + offset) 0)
            (pbytes dsz) acc)).run
          let d2 ← (Std.Call.mem (Std.Mem.Call.read
            (Model.BitVec.addInt (base + offset) (↑(pbytes dsz) : Int)) (pbytes dsz) acc)).run
          (setPair dsz true rtU Rt Rt2
            (Model.BitVec.castWidth (n := dsz / 8 * 8) (Model.BitVec.castWidth d1))
            (Model.BitVec.castWidth (n := dsz / 8 * 8) (Model.BitVec.castWidth d2))
            (wbTail Rn false false (base + offset))).run) s s'
    rw [hassoc]
    exact SPairAtE.bind
      (hread12 (base + offset) acc hacc s s' hs (by rw [hbase]))
      (fun p1 p2 t2 t2' _ ht2 =>
        spairE_setPair_ext dsz true rtU Rt Rt2 _ _ _ _ hocc hE hinv1 hinv2 hsinv1 hsinv2 hundef
          hspe' t2 t2' ht2)
  unfold pairLoadProg
  refine spairE_bump hocc hE (spairE_bump hocc hE (spairE_bump hocc hE ?_))
  unfold accGPRProg
  refine spairE_choose hocc hE (fun l s s' h => hundef _ l s s' h) fun D =>
    spairE_skip hocc hE (fun s s' h => accSites_agree_ns (hS h))
      (spairE_peek
        (V := fun a b => a = b ∧ ∃ r, a = accGPR0 .MemOp_LOAD false false tc D r)
        (fun s s' h => ⟨accGPR0_agree_ns (hS h) _ _ _ D, s.regs, rfl⟩)
        (fun acc _ ⟨e, r, hacc⟩ => ?_))
  subst e
  have hacc' : ∃ D r, acc = accGPR0 .MemOp_LOAD false false tc D r := ⟨D, r, hacc⟩
  change SProgPairE er S E ((S.drop (xFp Rt)).drop (xFp Rt2))
    (baseProg Rn fun base => body base acc) (baseProg Rn fun base => body base acc)
  unfold baseProg
  split
  · rename_i hsp
    unfold spCheckProg
    have hp : SProgPairE er S E ((S.drop (xFp Rt)).drop (xFp Rt2))
        (.peek (fun r => r.SP_EL0) fun base => body base acc)
        (.peek (fun r => r.SP_EL0) fun base => body base acc) :=
      spairE_peek_eq (fun a b h => sp_agree_ns (hS h))
        (fun a b hab => hbody a.regs.SP_EL0 acc hacc' a b hab (by simp [hsp]))
    exact spairE_bump hocc hE (spairE_skip hocc hE
      (fun a b h => by rw [regime0Sites_agree_ns (hS h)])
      (spairE_test (fun a b h => spBad_agree_ns (hS h))
        (spairE_call (V := Eq)
          (fun a b h => SPairAtE.ofSPairAt hE (hexc a b h)) fun _ _ _ => hp) hp))
  · rename_i hsp
    exact spairE_peek_eq (fun a b h => hRn a b h.1)
      (fun a b hab => hbody (rd64 Rn a.regs) acc hacc' a b hab (by simp [hsp]))

/-- Call-scoped state-invariant decoder rule for `Forms.LoadStore.LdpswOffset` (`LDPSW` signed
offset), dropping `xFp x.Rt` and `xFp x.Rt2` from `pub`. -/
theorem sldpswOffset_decode_pair_at_ns
    (hstep : Forms.LoadStore.LdpswOffset.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop} {Err : State → State → Prop}
    (hErr : ∀ t t', SLow ⟨aluLab pub pubMem, sinv⟩ t t' → Err t t')
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hspe : SpeIdle ⟨aluLab pub pubMem, sinv⟩)
    (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.LoadStore.LdpswOffset.form.seeIndex s.regs })
    (hsinvS : ∀ s, sinv s → Register.SPESampleInFlight.get s.regs = true →
      sinv { s with regs := speGPR s.regs })
    (real : Type) [SailReal real] (x : Forms.LoadStore.LdpswOffset.Fields)
    (hread12 : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false (Forms.LoadStore.LdpswOffset.tc x) D r) →
      ∀ s s' : State, SLow ⟨aluLab pub pubMem, sinv⟩ s s' →
        va = (if x.Rn.toNat = 31 then s.regs.SP_EL0 else rd64 x.Rn s.regs) +
          Forms.LoadStore.LdpswOffset.offset x →
        SPairAtE er Err ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
          (do let d1 ← (Std.Call.mem (Std.Mem.Call.read (Model.BitVec.addInt va 0)
                (pbytes (Forms.LoadStore.LdpswOffset.dsz x)) acc)).run
              let d2 ← (Std.Call.mem (Std.Mem.Call.read
                (Model.BitVec.addInt va (↑(pbytes (Forms.LoadStore.LdpswOffset.dsz x)) : Int))
                (pbytes (Forms.LoadStore.LdpswOffset.dsz x)) acc)).run
              pure (d1, d2))
          (do let d1 ← (Std.Call.mem (Std.Mem.Call.read (Model.BitVec.addInt va 0)
                (pbytes (Forms.LoadStore.LdpswOffset.dsz x)) acc)).run
              let d2 ← (Std.Call.mem (Std.Mem.Call.read
                (Model.BitVec.addInt va (↑(pbytes (Forms.LoadStore.LdpswOffset.dsz x)) : Int))
                (pbytes (Forms.LoadStore.LdpswOffset.dsz x)) acc)).run
              pure (d1, d2)) s s')
    (hexc : SPairM er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ⟨aluLab pub pubMem, sinv⟩ Eq
      (Std.Call.exc Exc.spAlignmentFault).run (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair er ⟨aluLab pub pubMem, sinv⟩)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hsinv1 : ∀ v s, sinv s → sinv { s with regs := writeX64 x.Rt v s.regs })
    (hsinv2 : ∀ v s, sinv s → sinv { s with regs := writeX64 x.Rt2 v s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.LoadStore.LdpswOffset.form s)
    (hu' : UserReady Forms.LoadStore.LdpswOffset.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAtE er Err
      (((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rt)).drop (xFp x.Rt2))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.LoadStore.LdpswOffset.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.LoadStore.LdpswOffset.data.encode x)) s s' := by
  let S : SLab := ⟨aluLab pub pubMem, sinv⟩
  let S' : SLab := (S.drop (xFp x.Rt)).drop (xFp x.Rt2)
  have hxb1 : ∀ w ∈ xFp x.Rt, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  have hxb2 : ∀ w ∈ xFp x.Rt2, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  have hsb : ∀ w ∈ speFp, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false := by decide
  have hbti : featureAt s.regs .FEAT_BTI = featureAt s'.regs .FEAT_BTI :=
    FeatureGate.feature_agree .FEAT_BTI hs.1.regs hf
  let b := featureAt s.regs .FEAT_BTI
  let c := EodCases.caseB Forms.LoadStore.LdpswOffset.D
    Forms.LoadStore.LdpswOffset.form.seeIndex [] b
  have hcm : c ∈ Forms.LoadStore.LdpswOffset.data.cases := by
    change c ∈ EodCases.cases _ _ _; unfold EodCases.cases; cases hb : b <;> simp [c, hb]
  have hctx : c.ctx.Holds s.regs := by simp [c, EodCases.caseB, Ctx.Holds, Atom.holds, b]
  have hctx' : c.ctx.Holds s'.regs := by simp [c, EodCases.caseB, Ctx.Holds, Atom.holds, b, hbti]
  have hst : ∀ c ∈ Forms.LoadStore.LdpswOffset.data.cases, ∀ (real : Type) [SailReal real]
      (x : Forms.LoadStore.LdpswOffset.data.Fields) (pc : Int) (s : State),
      UserReady Forms.LoadStore.LdpswOffset.form s → c.ctx.Holds s.regs →
        (__DecodeA64 (real := real) pc (Forms.LoadStore.LdpswOffset.data.encode x) : SailM Unit) s =
          (c.prog real x).run s := by
    have hl : Forms.LoadStore.LdpswOffset.data.lawful = false := rfl
    simpa only [FormData.Step, hl, Bool.false_eq_true, ↓reduceIte] using hstep
  have hr₁ := hst c hcm real x pc s hu hctx
  have hr₂ := hst c hcm real x pc s' hu' hctx'
  unfold SPairAtE; rw [hr₁, hr₂]
  have heodW : ∀ {p : Prog}, SProgPairE er S Err S' p p →
      SProgPairE er S Err S' (EodCases.eodW b p) (EodCases.eodW b p) := by
    intro p hp; unfold EodCases.eodW; cases b
    · exact hp
    · intro a b' hab
      show SPairAtE er Err S' (fun _ _ => True)
        (if btiFault a then _ else p.run) (if btiFault b' then _ else p.run) a b'
      rw [hab.1.inv a rfl, hab.1.inv' b' rfl]; exact hp a b' hab
  have hpair : ∀ rtU : Bool, SProgPairE er S Err S'
      (pairLoadProg (Forms.LoadStore.LdpswOffset.dsz x) true x.Rn x.Rt x.Rt2
        (Forms.LoadStore.LdpswOffset.offset x) false false false rtU
        (Forms.LoadStore.LdpswOffset.tc x))
      (pairLoadProg (Forms.LoadStore.LdpswOffset.dsz x) true x.Rn x.Rt x.Rt2
        (Forms.LoadStore.LdpswOffset.offset x) false false false rtU
        (Forms.LoadStore.LdpswOffset.tc x)) := fun rtU =>
    spairE_pairLoadProg_sw_at_ns (Forms.LoadStore.LdpswOffset.dsz x) x.Rn x.Rt x.Rt2
      (Forms.LoadStore.LdpswOffset.offset x) rtU (Forms.LoadStore.LdpswOffset.tc x)
      hocc hErr hsys hspe (rd64_low hRn)
      (fun v _ h => noBti_frames (x_frames _ v) hxb1 h)
      (fun v _ h => noBti_frames (x_frames _ v) hxb2 h)
      (fun _ h => noBti_frames spe_frames hsb h)
      hsinv1 hsinv2 hsinvS hread12 hexc hundef
  have hD : SProgPairE er S Err S'
      (Forms.LoadStore.LdpswOffset.D b x) (Forms.LoadStore.LdpswOffset.D b x) := by
    unfold Forms.LoadStore.LdpswOffset.D pairOverlapLD Forms.LoadStore.LdpswOffset.ovWB ldpOverlap
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · refine spairE_choose hocc hErr (hundef _) fun v => ?_
      cases Model.Int.toNatChecked v with
      | zero => exact heodW (spairE_raise_ext hErr (fun _ _ _ => rfl))
      | succ n =>
        cases n with
        | zero => exact heodW (spairE_raise_ext hErr (fun _ _ _ => rfl))
        | succ _ => exact heodW (hpair true)
    · exact heodW (hpair false)
  have hsee : ∀ a b', SLow S a b' →
      SLow S
        { a with regs := Register.SEE.set Forms.LoadStore.LdpswOffset.form.seeIndex a.regs }
        { b' with regs := Register.SEE.set Forms.LoadStore.LdpswOffset.form.seeIndex b'.regs } :=
    slow_setRegs_pub
      (fun _ => BtiStep.see_frames Forms.LoadStore.LdpswOffset.form.seeIndex)
      (fun _ => BtiStep.see_frames Forms.LoadStore.LdpswOffset.form.seeIndex)
      (fun a b' _ => BtiStep.see_agree Forms.LoadStore.LdpswOffset.form.seeIndex a.regs b'.regs)
      (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
      (fun _ h => h)
      (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
      (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
      hsinvSee hsinvSee
  dsimp only [c, EodCases.caseB, decodePrefix, BtiStep.bumps]
  exact spairE_setRegs hsee hD s s' hs

end IsaWitness.Forms.TwoRun
