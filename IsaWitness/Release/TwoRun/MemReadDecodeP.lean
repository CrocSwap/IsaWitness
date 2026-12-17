/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.TwoRun

/-!
# `Release.TwoRun.MemReadDecodeP`: `P`-carrying load/LDP decode pairing rules

Add-only `r`-restricted variants of `spair_loadU_at_ns`, `sloadU_decode_pair_at_ns`,
`spairE_pairLoadProg_at_ns`, and `sldpOffset_decode_pair_at_ns` whose `accGPRProg` peek
retains `P r` (supplied by `hP : ∀ s, sinv s → P s.regs`), eliminating the unconstrained-`r`
vacuity in `AlignedInScopeAt` / `PairAlignedInScopeAt`.

WARNING (`hexc` vacuous at EL0 labels, D2049): `hexc` (`SPairM ... (Call.exc .spAlignmentFault)`)
requires `SLow S` at the post-exception state, which leaves EL0; thus `hexc` is unsatisfiable at
every EL0 label (including `LoadTableInv r0`). For LDP with `Rn ≠ 31`, superseded by
`Release.TwoRun.MemReadDecodePX` / `Release.Export.TwoRunCycleLdpX` (`spairWX`).
LDR (`sloadU`): no `Rn ≠ 31` replacement yet; open.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface LdstKit Regime BtiStep Mem Forms.AddSubShift
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
open IsaWitness.Forms.TwoRun
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable [A : Facts] {er : Event → Event}

theorem spair_loadU_at_ns_P {S : SLab} {E : State → State → Prop} (dsz regsize : Nat)
    (signed : Bool)
    (Rn Rt : BitVec 5) (offset : BitVec 64)
    (P : Regs → Prop) (hP : ∀ s, S.sinv s → P s.regs)
    (hocc : SInvOccIndep S.sinv)
    (hE : ∀ t t', SLow S t t' → E t t')
    (hsys : ∀ l ∈ sysReadsNs, l ∈ S.lab.pub) (hspe : SpeIdle S)
    (hRn : ∀ s s' : State, Low S.lab s s' → rd64 Rn s.regs = rd64 Rn s'.regs)
    (hinvX : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt v r))
    (hinvS : ∀ r, S.lab.inv r → S.lab.inv (speGPR r))
    (hsinvX : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt v s.regs })
    (hsinvS : ∀ s, S.sinv s → Register.SPESampleInFlight.get s.regs = true →
      S.sinv { s with regs := speGPR s.regs })
    (hread : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false (Rn != 31#5) D r ∧ P r) →
      ∀ s s' : State, SLow S s s' →
        va = (if Rn.toNat = 31 then s.regs.SP_EL0 else rd64 Rn s.regs) + offset →
        SPairAtE er E S (fun _ _ => True)
          (Std.Call.mem (Mem.Call.read va (dbytes dsz) acc)).run
          (Std.Call.mem (Mem.Call.read va (dbytes dsz) acc)).run s s')
    (hexc : SPairM er S S S Eq (Std.Call.exc Exc.spAlignmentFault).run
      (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair er S) :
    SProgPairE er S E (S.drop (xFp Rt)) (loadUProg dsz regsize signed Rn Rt offset)
      (loadUProg dsz regsize signed Rn Rt offset) := by
  have hS : ∀ {s s' : State}, SLow S s s' → Agree sysReadsNs s.regs s'.regs :=
    fun h => fun l hl => h.1.regs l (hsys l hl)
  have hsysM : ∀ l ∈ sysReadsNs, l ∈ (S.drop (xFp Rt)).lab.pub := by
    intro l hl
    simp only [SLab.drop, Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true]
    refine ⟨hsys l hl, xFp_misses (fun i e => ?_)⟩
    subst e
    exact absurd hl (by revert i; decide)
  have hcont : ∀ d d' : BitVec (dbytes dsz * 8),
      SProgPairE er S E (S.drop (xFp Rt))
        (setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail)
        (setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d')) speTail) := by
    intro d d'
    unfold setX
    refine spairE_setRegs (M := S.drop (xFp Rt))
      (slow_setRegs (fun _ => x_frames _ _) (fun _ => x_frames _ _)
      (fun l hl => mem_drop hl) (fun _ h => h) (fun _ h => hinvX _ _ h)
      (fun _ h => hinvX _ _ h) (fun s h => hsinvX _ s h) (fun s h => hsinvX _ s h)) ?_
    exact spairE_speTail_ns hsysM (hspe.drop _) hinvS hsinvS
  have tail : ∀ (base : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false (Rn != 31#5) D r ∧ P r) →
      ∀ s s' : State, SLow S s s' →
        base = (if Rn.toNat = 31 then s.regs.SP_EL0 else rd64 Rn s.regs) →
        SPairAtE er E (S.drop (xFp Rt)) (fun _ _ => True)
          (Prog.call (fun _ => Std.Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc))
            fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail).run
          (Prog.call (fun _ => Std.Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc))
            fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail).run
          s s' := by
    intro base acc hacc s s' hs hbase
    show SPairAtE er E (S.drop (xFp Rt)) _
      ((Std.Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc)).run >>= fun d =>
        (setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail).run)
      ((Std.Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc)).run >>= fun d =>
        (setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail).run) s s'
    exact SPairAtE.bind (hread (base + offset) acc hacc s s' hs (by rw [hbase]))
      (fun d d' u u' _ hu => hcont d d' u u' hu)
  unfold loadUProg accGPRProg
  refine spairE_bump hocc hE (spairE_bump hocc hE (spairE_choose hocc hE
    (fun l s s' h => hundef _ l s s' h) fun D =>
    spairE_skip hocc hE (fun s s' h => accSites_agree_ns (hS h))
      (spairE_peek
        (V := fun a b => a = b ∧ ∃ r, a = accGPR0 .MemOp_LOAD false false (Rn != 31#5) D r ∧ P r)
        (fun s s' h => ⟨accGPR0_agree_ns (hS h) _ _ _ D, s.regs, rfl, hP s h.2.1⟩)
        (fun acc _ ⟨e, r, hacc, hrP⟩ => ?_))))
  subst e
  unfold baseProg
  split
  · rename_i hsp
    unfold spCheckProg
    have hp : SProgPairE er S E (S.drop (xFp Rt)) (.peek (fun r => r.SP_EL0) fun base =>
        .call (fun _ => Std.Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc))
          fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail)
        (.peek (fun r => r.SP_EL0) fun base =>
        .call (fun _ => Std.Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc))
          fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail) :=
      spairE_peek_eq (fun s s' h => sp_agree_ns (hS h))
        (fun s s' hs => tail s.regs.SP_EL0 acc ⟨D, r, hacc, hrP⟩ s s' hs (by simp [hsp]))
    exact spairE_bump hocc hE (spairE_skip hocc hE
      (fun s s' h => by rw [regime0Sites_agree_ns (hS h)])
      (spairE_test (fun s s' h => spBad_agree_ns (hS h))
        (spairE_call (V := Eq)
          (fun s s' h => SPairAtE.ofSPairAt hE (hexc s s' h)) fun _ _ _ => hp) hp))
  · rename_i hsp
    exact spairE_peek_eq (fun s s' h => hRn s s' h.1)
      (fun s s' hs => tail (rd64 Rn s.regs) acc ⟨D, r, hacc, hrP⟩ s s' hs (by simp [hsp]))


theorem sloadU_decode_pair_at_ns_P {f : Form} (d : FormData f) (hl : d.lawful = false)
    (hstep : d.Step)
    (Ex : BtiStep.ExecSpec d.Fields) (see : Int) (ks : List Nat)
    (hc : d.cases = BtiStep.cases Ex see ks) (Rn Rt : d.Fields → BitVec 5)
    (dsz : d.Fields → Nat) (offset : d.Fields → BitVec 64)
    (hE : ∀ x, ∃ b c, Ex.prog x = loadUProg (dsz x) b c (Rn x) (Rt x) (offset x))
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    {Err : State → State → Prop}
    (hErr : ∀ t t', SLow ⟨aluLab pub pubMem, sinv⟩ t t' → Err t t')
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hspe : SpeIdle ⟨aluLab pub pubMem, sinv⟩)
    (P : Regs → Prop) (hP : ∀ s, sinv s → P s.regs)
    (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set see s.regs })
    (hsinvS : ∀ s, sinv s → Register.SPESampleInFlight.get s.regs = true →
      sinv { s with regs := speGPR s.regs })
    (real : Type) [SailReal real] (x : d.Fields)
    (hread : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false (Rn x != 31#5) D r ∧ P r) →
      ∀ s s' : State, SLow ⟨aluLab pub pubMem, sinv⟩ s s' →
        va = (if (Rn x).toNat = 31 then s.regs.SP_EL0 else rd64 (Rn x) s.regs) + offset x →
        SPairAtE er Err ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
          (Std.Call.mem (Mem.Call.read va (dbytes (dsz x)) acc)).run
          (Std.Call.mem (Mem.Call.read va (dbytes (dsz x)) acc)).run s s')
    (hexc : SPairM er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ⟨aluLab pub pubMem, sinv⟩ Eq
      (Std.Call.exc Exc.spAlignmentFault).run (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair er ⟨aluLab pub pubMem, sinv⟩)
    (hRn : ∀ hn : (Rn x).toNat < 31, Loc.gpr ⟨(Rn x).toNat, hn⟩ ∈ pub)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := writeX64 (Rt x) v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady f s) (hu' : UserReady f s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAtE er Err
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp (Rt x))) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  have hxb : ∀ w ∈ xFp (Rt x), ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  have hsb : ∀ w ∈ speFp, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false := by decide
  obtain ⟨c, hcm, hctx⟩ := (hc ▸ BtiStep.covers f Ex see ks s hu)
  have hctx' : c.ctx.Holds s'.regs := (hc ▸ btiCases_ctx Ex see ks hf) c hcm s s' hs.1 hctx
  have hst : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields) (pc : Int)
      (s : State), UserReady f s → c.ctx.Holds s.regs →
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = (c.prog real x).run s := by
    simpa only [FormData.Step, hl, Bool.false_eq_true, ↓reduceIte] using hstep
  have hr₁ := hst c hcm real x pc s hu hctx
  have hr₂ := hst c hcm real x pc s' hu' hctx'
  unfold SPairAtE
  rw [hr₁, hr₂]
  rw [hc] at hcm
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hcm
  have hS : SProgPairE er ⟨aluLab pub pubMem, sinv⟩ Err
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp (Rt x)))
      (Ex.prog x) (Ex.prog x) := by
    obtain ⟨b, cg, e⟩ := hE x
    rw [e]
    exact spair_loadU_at_ns_P (P := P) (hP := hP) (dsz x) b cg (Rn x) (Rt x) (offset x)
      hocc hErr hsys hspe (rd64_low hRn)
      (fun v _ h => noBti_frames (x_frames _ v) hxb h) (fun _ h => noBti_frames spe_frames hsb h)
      hsinvX hsinvS hread hexc hundef
  have hsee : ∀ a b, SLow ⟨aluLab pub pubMem, sinv⟩ a b →
      SLow ⟨aluLab pub pubMem, sinv⟩
        { a with regs := Register.SEE.set see a.regs }
        { b with regs := Register.SEE.set see b.regs } :=
    slow_setRegs_pub (fun _ => BtiStep.see_frames see) (fun _ => BtiStep.see_frames see)
      (fun a b _ => BtiStep.see_agree see a.regs b.regs)
      (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
      (fun _ h => h)
      (fun _ h => noBti_frames (BtiStep.see_frames see) see_misses_bti h)
      (fun _ h => noBti_frames (BtiStep.see_frames see) see_misses_bti h)
      hsinvSee hsinvSee
  rcases hcm with rfl | rfl
  · exact spairE_setRegs hsee (spairE_bumps hocc hErr ks hS) s s' hs
  · refine spairE_setRegs hsee (spairE_bumps hocc hErr ks ?_) s s' hs
    intro a b hab
    show SPairAtE er Err _ _ (if btiFault a then _ else (Ex.prog x).run)
      (if btiFault b then _ else (Ex.prog x).run) a b
    rw [hab.1.inv a rfl, hab.1.inv' b rfl]
    exact hS a b hab


omit A in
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

private theorem spairE_setPair {S S' : SLab} {E : State → State → Prop}
    (dsz : Nat) (signed rtU : Bool) (Rt Rt2 : BitVec 5)
    (d₁ d₂ d₁' d₂' : BitVec dsz) {k₁ k₂ : Prog}
    (hocc : SInvOccIndep S.sinv)
    (hE : ∀ t t', SLow S t t' → E t t')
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
        (fun s h => hsi v₁ s h) (fun s h => hsi v₂ s h))
      hp
  unfold setPair
  split
  · exact spairE_choose hocc hE (hundef _) fun u₁ =>
      spairE_choose hocc hE (hundef _) fun u₂ =>
        hdrop S Rt _ _ hinv1 hsinv1 _ _
          (hdrop (S.drop (xFp Rt)) Rt2 _ _ hinv2 hsinv2 _ _ hk)
  · exact hdrop S Rt _ _ hinv1 hsinv1 _ _
      (hdrop (S.drop (xFp Rt)) Rt2 _ _ hinv2 hsinv2 _ _ hk)


theorem spairE_pairLoadProg_at_ns_P {S : SLab} {E : State → State → Prop}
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
    (hexc : SPairM er S S S Eq
      (Std.Call.exc Exc.spAlignmentFault).run (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair er S) :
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
          spairE_setPair dsz false rtU Rt Rt2 _ _ _ _ hocc hE hinv1 hinv2 hsinv1 hsinv2 hundef
            hspe) t₁ t₂ ht)
  unfold pairLoadProg
  refine spairE_bump hocc hE (spairE_bump hocc hE (spairE_bump hocc hE ?_))
  unfold accGPRProg
  refine spairE_choose hocc hE (fun l s s' h => hundef _ l s s' h) fun D =>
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


theorem sldpOffset_decode_pair_at_ns_P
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
    (hexc : SPairM er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ⟨aluLab pub pubMem, sinv⟩ Eq
      (Std.Call.exc Exc.spAlignmentFault).run (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair er ⟨aluLab pub pubMem, sinv⟩)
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
    spairE_pairLoadProg_at_ns_P (P := P) (hP := hP) (Forms.LoadStore.LdpOffset.dsz x)
      x.Rn x.Rt x.Rt2
      (Forms.LoadStore.LdpOffset.offset x) rtU (Forms.LoadStore.LdpOffset.tc x)
      hocc hErr hsys hspe hlse (rd64_low hRn)
      (fun v _ h => noBti_frames (x_frames _ v) hxb1 h)
      (fun v _ h => noBti_frames (x_frames _ v) hxb2 h)
      (fun _ h => noBti_frames spe_frames hsb h)
      hsinv1 hsinv2 hsinvS hreadP hexc hundef
  have hD : SProgPairE er S Err S'
      (Forms.LoadStore.LdpOffset.D b x) (Forms.LoadStore.LdpOffset.D b x) := by
    unfold Forms.LoadStore.LdpOffset.D pairOverlapLD Forms.LoadStore.LdpOffset.ovWB ldpOverlap
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · refine spairE_choose hocc hErr (hundef _) fun v => ?_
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


end IsaWitness.Release.TwoRun
