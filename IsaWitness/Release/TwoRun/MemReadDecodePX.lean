/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.Release.TwoRun.MemReadDecodeP

/-!
# `Release.TwoRun.MemReadDecodePX`: the LDP decode pairing without `hexc` / `hundef` (`Rn ≠ 31`)

`MemReadDecodeP.spairE_pairLoadProg_at_ns_P` and `sldpOffset_decode_pair_at_ns_P` take
* `hexc`: the SP-alignment fault pairing, with the error state at the start label. The fault is an
  exception entry (`AArch64_TakeException` leaves EL0, then throws), so at any label whose state
  invariant pins EL0 (CT0's `LtbCoreM`, `Debug.UserCtx`) `hexc` has no satisfying pair, and the
  rules are vacuous there (D2049; reviewer-2 HIGH). `hexc` is used only on the `Rn = 31` branch.
* `hundef`: every draw (`SUndefPair`, all model generators), where the program draws only
  `.model .AccessDescriptor` (`accGPRProg`), `.bits` (`setPair`, unknown halves) and
  `.range 0 2` (`ldpOverlap`).
The `X` copies here take `hRn31 : Rn.toNat ≠ 31` in place of `hexc` (the branch is dead) and prove
the three draw pairings for every label (`spair_draw`: a draw reads only the choice state and
leaves the state unchanged), so neither premise remains.
-/

public section
namespace IsaWitness.Release.TwoRun.DecodePX
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface LdstKit Regime BtiStep Mem Forms.AddSubShift
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
open IsaWitness.Forms.TwoRun IsaWitness.Release.TwoRun
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable [A : Facts] {er : Event → Event}

/-- A draw that reads only the choice state and leaves the state unchanged pairs at every label. -/
theorem spair_draw {S : SLab} {α : Type} (u : Undef α)
    (hu : ∀ (l : ChoiceLabel) (s₁ s₂ : State), s₁.choiceState = s₂.choiceState →
      ∃ v, u.run l s₁ = .ok v s₁ ∧ u.run l s₂ = .ok v s₂) :
    ∀ l s s', SLow S s s' → SPairAt er S S Eq (u.run l) (u.run l) s s' := by
  intro l s s' h
  obtain ⟨v, h1, h2⟩ := hu l s s' h.1.choice
  unfold SPairAt
  rw [h1, h2]
  exact ⟨rfl, SameObs.nil rfl rfl, h⟩

theorem draw_bits (n : Nat) : ∀ (l : ChoiceLabel) (s₁ s₂ : State),
    s₁.choiceState = s₂.choiceState →
    ∃ v, (Undef.bits n).run l s₁ = .ok v s₁ ∧ (Undef.bits n).run l s₂ = .ok v s₂ := by
  intro l s₁ s₂ hcs
  cases s₁; cases s₂; cases hcs
  exact ⟨_, rfl, rfl⟩

theorem draw_range02 : ∀ (l : ChoiceLabel) (s₁ s₂ : State),
    s₁.choiceState = s₂.choiceState →
    ∃ v, (Undef.range 0 2).run l s₁ = .ok v s₁ ∧ (Undef.range 0 2).run l s₂ = .ok v s₂ := by
  intro l s₁ s₂ hcs
  cases s₁; cases s₂; cases hcs
  exact ⟨_, rfl, rfl⟩

theorem draw_accDesc : ∀ (l : ChoiceLabel) (s₁ s₂ : State),
    s₁.choiceState = s₂.choiceState →
    ∃ v, (Undef.model .AccessDescriptor).run l s₁ = .ok v s₁ ∧
      (Undef.model .AccessDescriptor).run l s₂ = .ok v s₂ := by
  intro l s₁ s₂ hcs
  cases s₁; cases s₂; cases hcs
  exact ⟨_, rfl, rfl⟩

private theorem bigEnd_agree {r r' : Model.Regs} (e : SysEq r r') : bigEnd r = bigEnd r' := by
  simp [bigEnd, sctlr0, hostAt_agree e, e.b64 .SCTLR_EL1 (by decide),
    e.b64 .SCTLR_EL2 (by decide)]


private theorem bigEnd_agree_ns {r r' : Model.Regs} (h : Agree sysReadsNs r r') :
    bigEnd r = bigEnd r' := by
  have := bigEnd_agree (sysEq_nsZ h); exact this

omit A in
private theorem spairE_raise {S S' : SLab} {E : State → State → Prop}
    (hE : ∀ t t', SLow S t t' → E t t')
    {f : State → Model.exception} (hf : ∀ s s', SLow S s s' → f s = f s') :
    SProgPairE er S E S' (.raise f) (.raise f) := by
  intro s s' h
  show SResRelE er E S' (fun _ _ => True) s s'
    (.error (Error.User (f s)) s) (.error (Error.User (f s')) s')
  exact ⟨by rw [hf s s' h], ⟨[], [], by simp, by simp, rfl⟩, hE s s' h⟩

private theorem spairE_bigEndProg_ns {S S' : SLab} {E : State → State → Prop}
    (hocc : SInvOccIndep S.sinv)
    (hE : ∀ t t', SLow S t t' → E t t')
    (hsys : ∀ l ∈ sysReadsNs, l ∈ S.lab.pub)
    {k₁ k₂ : Bool → Prog}
    (hk : ∀ be, SProgPairE er S E S' (k₁ be) (k₂ be)) :
    SProgPairE er S E S' (bigEndProg k₁) (bigEndProg k₂) := by
  have hS : ∀ {s s' : State}, SLow S s s' → Agree sysReadsNs s.regs s'.regs :=
    fun h => fun l hl => h.1.regs l (hsys l hl)
  unfold bigEndProg
  exact spairE_bump hocc hE
    (spairE_skip hocc hE (fun s s' h => by rw [regime0Sites_agree_ns (hS h)])
      (spairE_bump hocc hE
        (spairE_peek (V := Eq) (fun s s' h => bigEnd_agree_ns (hS h))
          (fun be _ h => h ▸ hk be))))

private theorem spairE_setPairX {S S' : SLab} {E : State → State → Prop}
    (dsz : Nat) (signed rtU : Bool) (Rt Rt2 : BitVec 5)
    (d₁ d₂ d₁' d₂' : BitVec dsz) {k₁ k₂ : Prog}
    (hocc : SInvOccIndep S.sinv)
    (hE : ∀ t t', SLow S t t' → E t t')
    (hinv1 : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt v r))
    (hinv2 : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt2 v r))
    (hsinv1 : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt v s.regs })
    (hsinv2 : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt2 v s.regs })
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
        (fun s h => hsi v₁ s h) (fun s h => hsi v₂ s h))
      hp
  unfold setPair
  split
  · exact spairE_choose hocc hE (spair_draw _ (draw_bits _)) fun u₁ =>
      spairE_choose hocc hE (spair_draw _ (draw_bits _)) fun u₂ =>
        hdrop S Rt _ _ hinv1 hsinv1 _ _
          (hdrop (S.drop (xFp Rt)) Rt2 _ _ hinv2 hsinv2 _ _ hk)
  · exact hdrop S Rt _ _ hinv1 hsinv1 _ _
      (hdrop (S.drop (xFp Rt)) Rt2 _ _ hinv2 hsinv2 _ _ hk)


theorem spairE_pairLoadProg_at_ns_PX {S : SLab} {E : State → State → Prop}
    (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (rtU tc : Bool)
    (P : Regs → Prop) (hP : ∀ s, S.sinv s → P s.regs)
    (hocc : SInvOccIndep S.sinv)
    (hE : ∀ t t', SLow S t t' → E t t')
    (hsys : ∀ l ∈ sysReadsNs, l ∈ S.lab.pub) (hspe : SpeIdle S)
    (hlse : ∀ s, S.sinv s → featureAt s.regs .FEAT_LSE2 = true)
    (hRn : ∀ s s', Low S.lab s s' → rd64 Rn s.regs = rd64 Rn s'.regs)
    (hinv1 : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt v r))
    (hinv2 : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt2 v r))
    (hinvS : ∀ r, S.lab.inv r → S.lab.inv (speGPR r))
    (hsinv1 : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt v s.regs })
    (hsinv2 : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt2 v s.regs })
    (hsinvS : ∀ s, S.sinv s → Register.SPESampleInFlight.get s.regs = true →
      S.sinv { s with regs := speGPR s.regs })
    (hreadP : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false tc D r ∧ P r) →
      ∀ s s' : State, SLow S s s' →
        va = (if Rn.toNat = 31 then s.regs.SP_EL0 else rd64 Rn s.regs) + offset →
        SPairAtE er E S (fun _ _ => True)
          (Std.Call.mem (Mem.Call.readP va (pbytes2 dsz) acc true)).run
          (Std.Call.mem (Mem.Call.readP va (pbytes2 dsz) acc true)).run s s')
    (hRn31 : Rn.toNat ≠ 31) :
    SProgPairE er S E ((S.drop (xFp Rt)).drop (xFp Rt2))
      (pairLoadProg dsz false Rn Rt Rt2 offset false false false rtU tc)
      (pairLoadProg dsz false Rn Rt Rt2 offset false false false rtU tc) := by
  have hS : ∀ {s s' : State}, SLow S s s' → Agree sysReadsNs s.regs s'.regs :=
    fun h => fun l hl => h.1.regs l (hsys l hl)
  have hnoGpr : ∀ l ∈ sysReadsNs, ∀ i, l ≠ Loc.gpr i := fun l hl i e => by
    subst e; exact absurd hl (by revert i; decide)
  have hsysDrop : ∀ l ∈ sysReadsNs, l ∈ ((S.drop (xFp Rt)).drop (xFp Rt2)).lab.pub := by
    intro l hl
    simp only [SLab.drop, Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true]
    exact ⟨⟨hsys l hl, xFp_misses (hnoGpr l hl)⟩, xFp_misses (hnoGpr l hl)⟩
  have hspe : SProgPairE er ((S.drop (xFp Rt)).drop (xFp Rt2)) E
      ((S.drop (xFp Rt)).drop (xFp Rt2)) speTail speTail :=
    spairE_speTail_ns hsysDrop ((hspe.drop _).drop _) hinvS hsinvS
  let body (base : BitVec 64) (acc : AccessDescriptor) : Prog :=
    Prog.test (fun s => featureAt s.regs .FEAT_LSE2 && !false)
      (.call (fun _ => Std.Call.mem
          (Mem.Call.readP (if (!false) = true then base + offset else base)
            (pbytes2 dsz) acc true))
        fun full => bigEndProg fun be =>
          setPair dsz false rtU Rt Rt2
            (halves dsz be (Model.BitVec.castWidth full)).fst
            (halves dsz be (Model.BitVec.castWidth full)).snd
            (wbTail Rn false false (base + offset)))
      (.call (fun _ => Std.Call.mem
          (Mem.Call.read (Model.BitVec.addInt
            (if (!false) = true then base + offset else base) 0) (pbytes dsz) acc))
        fun d1 => .call (fun _ => Std.Call.mem
          (Mem.Call.read (Model.BitVec.addInt
            (if (!false) = true then base + offset else base) (↑(pbytes dsz) : Int))
            (pbytes dsz) acc))
          fun d2 => setPair dsz false rtU Rt Rt2
            (Model.BitVec.castWidth (n := dsz / 8 * 8) (Model.BitVec.castWidth d1))
            (Model.BitVec.castWidth (n := dsz / 8 * 8) (Model.BitVec.castWidth d2))
            (wbTail Rn false false (base + offset)))
  have hbody : ∀ (base : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false tc D r ∧ P r) →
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
      (do let full ← (Std.Call.mem (Mem.Call.readP (base + offset) (pbytes2 dsz) acc true)).run
          (bigEndProg fun be =>
            setPair dsz false rtU Rt Rt2
              (halves dsz be (Model.BitVec.castWidth full)).fst
              (halves dsz be (Model.BitVec.castWidth full)).snd
              (wbTail Rn false false (base + offset))).run)
      (do let full ← (Std.Call.mem (Mem.Call.readP (base + offset) (pbytes2 dsz) acc true)).run
          (bigEndProg fun be =>
            setPair dsz false rtU Rt Rt2
              (halves dsz be (Model.BitVec.castWidth full)).fst
              (halves dsz be (Model.BitVec.castWidth full)).snd
              (wbTail Rn false false (base + offset))).run) s s'
    exact SPairAtE.bind (hreadP (base + offset) acc hacc s s' hs (by rw [hbase]))
      (fun full₁ full₂ t₁ t₂ _ ht =>
        spairE_bigEndProg_ns hocc hE hsys (fun be =>
          spairE_setPairX dsz false rtU Rt Rt2 _ _ _ _ hocc hE hinv1 hinv2 hsinv1 hsinv2
            hspe) t₁ t₂ ht)
  unfold pairLoadProg
  refine spairE_bump hocc hE (spairE_bump hocc hE (spairE_bump hocc hE ?_))
  unfold accGPRProg
  refine spairE_choose hocc hE (spair_draw _ draw_accDesc) fun D =>
    spairE_skip hocc hE (fun s s' h => accSites_agree_ns (hS h))
      (spairE_peek
        (V := fun a b => a = b ∧ ∃ r, a = accGPR0 .MemOp_LOAD false false tc D r ∧ P r)
        (fun s s' h => ⟨accGPR0_agree_ns (hS h) _ _ _ D, s.regs, rfl, hP s h.2.1⟩)
        (fun acc _ ⟨e, r, hacc, hrP⟩ => ?_))
  subst e
  have hacc' : ∃ D r, acc = accGPR0 .MemOp_LOAD false false tc D r ∧ P r := ⟨D, r, hacc, hrP⟩
  change SProgPairE er S E ((S.drop (xFp Rt)).drop (xFp Rt2))
    (baseProg Rn fun base => body base acc) (baseProg Rn fun base => body base acc)
  unfold baseProg
  split
  · rename_i hsp
    exact absurd (by simpa using hsp) hRn31
  · rename_i hsp
    exact spairE_peek_eq (fun a b h => hRn a b h.1)
      (fun a b hab => hbody (rd64 Rn a.regs) acc hacc' a b hab (by simp [hsp]))


theorem sldpOffset_decode_pair_at_ns_PX
    (hstep : Forms.LoadStore.LdpOffset.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    {Err : State → State → Prop}
    (hErr : ∀ t t', SLow ⟨aluLab pub pubMem, sinv⟩ t t' → Err t t')
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hspe : SpeIdle ⟨aluLab pub pubMem, sinv⟩)
    (hlse : ∀ s, sinv s → featureAt s.regs .FEAT_LSE2 = true)
    (P : Regs → Prop) (hP : ∀ s, sinv s → P s.regs)
    (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs })
    (hsinvS : ∀ s, sinv s → Register.SPESampleInFlight.get s.regs = true →
      sinv { s with regs := speGPR s.regs })
    (real : Type) [SailReal real] (x : Forms.LoadStore.LdpOffset.Fields)
    (hreadP : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false (Forms.LoadStore.LdpOffset.tc x) D r ∧ P r) →
      ∀ s s' : State, SLow ⟨aluLab pub pubMem, sinv⟩ s s' →
        va = (if x.Rn.toNat = 31 then s.regs.SP_EL0 else rd64 x.Rn s.regs) +
          Forms.LoadStore.LdpOffset.offset x →
        SPairAtE er Err ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
          (Std.Call.mem
            (Mem.Call.readP va (pbytes2 (Forms.LoadStore.LdpOffset.dsz x)) acc true)).run
          (Std.Call.mem
            (Mem.Call.readP va (pbytes2 (Forms.LoadStore.LdpOffset.dsz x)) acc true)).run
          s s')
    (hRn31 : x.Rn.toNat ≠ 31)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hsinv1 : ∀ v s, sinv s → sinv { s with regs := writeX64 x.Rt v s.regs })
    (hsinv2 : ∀ v s, sinv s → sinv { s with regs := writeX64 x.Rt2 v s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.LoadStore.LdpOffset.form s)
    (hu' : UserReady Forms.LoadStore.LdpOffset.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAtE er Err
      (((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rt)).drop (xFp x.Rt2))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.LoadStore.LdpOffset.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.LoadStore.LdpOffset.data.encode x)) s s' := by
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
  let c := EodCases.caseB Forms.LoadStore.LdpOffset.D
    Forms.LoadStore.LdpOffset.form.seeIndex [] b
  have hcm : c ∈ Forms.LoadStore.LdpOffset.data.cases := by
    change c ∈ EodCases.cases _ _ _
    unfold EodCases.cases
    cases hb : b <;> simp [c, hb]
  have hctx : c.ctx.Holds s.regs := by
    simp [c, EodCases.caseB, Ctx.Holds, Atom.holds, b]
  have hctx' : c.ctx.Holds s'.regs := by
    simp [c, EodCases.caseB, Ctx.Holds, Atom.holds, b, hbti]
  have hst : ∀ c ∈ Forms.LoadStore.LdpOffset.data.cases, ∀ (real : Type) [SailReal real]
      (x : Forms.LoadStore.LdpOffset.data.Fields) (pc : Int) (s : State),
      UserReady Forms.LoadStore.LdpOffset.form s → c.ctx.Holds s.regs →
        (__DecodeA64 (real := real) pc (Forms.LoadStore.LdpOffset.data.encode x) : SailM Unit) s =
          (c.prog real x).run s := by
    have hl : Forms.LoadStore.LdpOffset.data.lawful = false := rfl
    simpa only [FormData.Step, hl, Bool.false_eq_true, ↓reduceIte] using hstep
  have hr₁ := hst c hcm real x pc s hu hctx
  have hr₂ := hst c hcm real x pc s' hu' hctx'
  unfold SPairAtE
  rw [hr₁, hr₂]
  have heodW : ∀ {p : Prog}, SProgPairE er S Err S' p p →
      SProgPairE er S Err S' (EodCases.eodW b p) (EodCases.eodW b p) := by
    intro p hp
    unfold EodCases.eodW
    cases b
    · exact hp
    · intro a b' hab
      show SPairAtE er Err S' (fun _ _ => True)
        (if btiFault a then _ else p.run) (if btiFault b' then _ else p.run) a b'
      rw [hab.1.inv a rfl, hab.1.inv' b' rfl]
      exact hp a b' hab
  have hpair : ∀ rtU : Bool, SProgPairE er S Err S'
      (pairLoadProg (Forms.LoadStore.LdpOffset.dsz x) false x.Rn x.Rt x.Rt2
        (Forms.LoadStore.LdpOffset.offset x) false false false rtU
        (Forms.LoadStore.LdpOffset.tc x))
      (pairLoadProg (Forms.LoadStore.LdpOffset.dsz x) false x.Rn x.Rt x.Rt2
        (Forms.LoadStore.LdpOffset.offset x) false false false rtU
        (Forms.LoadStore.LdpOffset.tc x)) := fun rtU =>
    spairE_pairLoadProg_at_ns_PX (P := P) (hP := hP) (Forms.LoadStore.LdpOffset.dsz x)
      x.Rn x.Rt x.Rt2
      (Forms.LoadStore.LdpOffset.offset x) rtU (Forms.LoadStore.LdpOffset.tc x)
      hocc hErr hsys hspe hlse (rd64_low hRn)
      (fun v _ h => noBti_frames (x_frames _ v) hxb1 h)
      (fun v _ h => noBti_frames (x_frames _ v) hxb2 h)
      (fun _ h => noBti_frames spe_frames hsb h)
      hsinv1 hsinv2 hsinvS hreadP hRn31
  have hD : SProgPairE er S Err S'
      (Forms.LoadStore.LdpOffset.D b x) (Forms.LoadStore.LdpOffset.D b x) := by
    unfold Forms.LoadStore.LdpOffset.D pairOverlapLD Forms.LoadStore.LdpOffset.ovWB ldpOverlap
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · refine spairE_choose hocc hErr (spair_draw _ draw_range02) fun v => ?_
      cases Model.Int.toNatChecked v with
      | zero => exact heodW (spairE_raise hErr (fun _ _ _ => rfl))
      | succ n =>
        cases n with
        | zero => exact heodW (spairE_raise hErr (fun _ _ _ => rfl))
        | succ _ => exact heodW (hpair true)
    · exact heodW (hpair false)
  have hsee : ∀ a b', SLow S a b' →
      SLow S
        { a with regs := Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex a.regs }
        { b' with regs := Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex b'.regs } :=
    slow_setRegs_pub
      (fun _ => BtiStep.see_frames Forms.LoadStore.LdpOffset.form.seeIndex)
      (fun _ => BtiStep.see_frames Forms.LoadStore.LdpOffset.form.seeIndex)
      (fun a b' _ => BtiStep.see_agree Forms.LoadStore.LdpOffset.form.seeIndex a.regs b'.regs)
      (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
      (fun _ h => h)
      (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
      (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
      hsinvSee hsinvSee
  exact spairE_setRegs hsee hD s s' hs


end IsaWitness.Release.TwoRun.DecodePX
