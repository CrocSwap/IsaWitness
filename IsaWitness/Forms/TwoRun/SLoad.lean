/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Tools.STwoRun
public import IsaWitness.Forms.TwoRun.Load

/-!
# `Forms.TwoRun.SLoad`: state-invariant two-run rule for aligned GPR loads (D1678)

State-invariant counterpart of `Forms.TwoRun.Load`: lifts `loadUProg` and its `BtiStep` decoder
rule to `SLab` / `SPairAt` / `SProgPair` carrying `SMemReadPair` and a `State → Prop` invariant
`S.sinv` (such as `TablesPublic`), preserved across `choiceOcc` updates and register updates (`SEE`,
`writeX64 Rt v`, `speGPR`).
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface LdstKit Regime BtiStep Mem Forms.AddSubShift
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

variable [A : Facts] {er : Event → Event}

/-- State-invariant taint rule: the footprint may receive secret data; `sinv` is preserved across
the register update. -/
theorem slow_setRegs {S M : SLab} {g g' : State → Regs → Regs} {fp : Footprint}
    (fr : ∀ s, fp.Frames (g s)) (fr' : ∀ s, fp.Frames (g' s))
    (hpub : ∀ l ∈ M.lab.pub, l ∈ S.lab.pub ∧ ∀ w ∈ fp, w.overlaps l = false)
    (hmem : ∀ pa, M.lab.pubMem pa → S.lab.pubMem pa)
    (hinv : ∀ s : State, S.lab.inv s.regs → M.lab.inv (g s s.regs))
    (hinv' : ∀ s : State, S.lab.inv s.regs → M.lab.inv (g' s s.regs))
    (hsinv : ∀ s : State, S.sinv s → M.sinv { s with regs := g s s.regs })
    (hsinv' : ∀ s : State, S.sinv s → M.sinv { s with regs := g' s s.regs }) :
    ∀ s s', SLow S s s' →
      SLow M { s with regs := g s s.regs } { s' with regs := g' s' s'.regs } :=
  fun s s' h =>
    ⟨low_setRegs fr fr' hpub hmem hinv hinv' s s' h.1, hsinv s h.2.1, hsinv' s' h.2.2⟩

/-- State-invariant public update: the footprint's values agree and `sinv` is preserved. -/
theorem slow_setRegs_pub {S M : SLab} {g g' : State → Regs → Regs} {fp : Footprint}
    (fr : ∀ s, fp.Frames (g s)) (fr' : ∀ s, fp.Frames (g' s))
    (hw : ∀ s s', SLow S s s' → Agree fp (g s s.regs) (g' s' s'.regs))
    (hpub : ∀ l ∈ M.lab.pub, l ∈ fp ∨ (l ∈ S.lab.pub ∧ ∀ w ∈ fp, w.overlaps l = false))
    (hmem : ∀ pa, M.lab.pubMem pa → S.lab.pubMem pa)
    (hinv : ∀ s : State, S.lab.inv s.regs → M.lab.inv (g s s.regs))
    (hinv' : ∀ s : State, S.lab.inv s.regs → M.lab.inv (g' s s.regs))
    (hsinv : ∀ s : State, S.sinv s → M.sinv { s with regs := g s s.regs })
    (hsinv' : ∀ s : State, S.sinv s → M.sinv { s with regs := g' s s.regs }) :
    ∀ s s', SLow S s s' →
      SLow M { s with regs := g s s.regs } { s' with regs := g' s' s'.regs } := by
  intro s s' h
  refine ⟨⟨?_, h.1.choice, h.1.occ, fun pa hp => h.1.mem pa (hmem pa hp),
      hinv s h.1.inv, hinv' s' h.1.inv'⟩, hsinv s h.2.1, hsinv' s' h.2.2⟩
  intro l hl
  rcases hpub l hl with hf | ⟨hlS, hno⟩
  · exact hw s s' h l hf
  · exact agree_frames_pair (fr s) (fr' s') hno (agree_one h.1.regs hlS) l
      (List.mem_singleton_self l)

omit A in
theorem spair_bumps {S Se S' : SLab} (hocc : SInvOccIndep S.sinv) (ks : List Nat) {p q : Prog}
    (hp : SProgPair er S Se S' p q) :
    SProgPair er S Se S' (BtiStep.bumps ks p) (BtiStep.bumps ks q) := by
  induction ks with
  | nil => exact hp
  | cons k ks ih => exact spair_bump hocc ih

/-- State-invariant decode prefix: `SEE` receives a constant and `sinv` is preserved. -/
theorem spair_decodePrefix {S Se S' : SLab} (hocc : SInvOccIndep S.sinv) {see : Int}
    {ks : List Nat} {p q : Prog}
    (hsee : ∀ l ∈ S.lab.pub, l ∈ BtiStep.seeFootprint ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ BtiStep.seeFootprint, w.overlaps l = false))
    (hinv : ∀ r, S.lab.inv r → S.lab.inv (Register.SEE.set see r))
    (hsinv : ∀ s : State, S.sinv s → S.sinv { s with regs := Register.SEE.set see s.regs })
    (hp : SProgPair er S Se S' p q) :
    SProgPair er S Se S' (BtiStep.decodePrefix see ks p) (BtiStep.decodePrefix see ks q) :=
  spair_setRegs
    (slow_setRegs_pub (fun _ => BtiStep.see_frames see) (fun _ => BtiStep.see_frames see)
      (fun s s' _ => BtiStep.see_agree see s.regs s'.regs) hsee (fun _ h => h)
      (fun _ h => hinv _ h) (fun _ h => hinv _ h) hsinv hsinv)
    (spair_bumps hocc ks hp)

/-- State-invariant `BtiStep` case lift. -/
theorem spair_btiCases {F : Type} (E : BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    {S Se S' : SLab} (hocc : SInvOccIndep S.sinv)
    (hsee : ∀ l ∈ S.lab.pub, l ∈ BtiStep.seeFootprint ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ BtiStep.seeFootprint, w.overlaps l = false))
    (hinv : ∀ r, S.lab.inv r → S.lab.inv (Register.SEE.set see r))
    (hsinv : ∀ s : State, S.sinv s → S.sinv { s with regs := Register.SEE.set see s.regs })
    (hbti : ∀ r, S.lab.inv r → NoBti r) (x : F)
    (hE : SProgPair er S Se S' (E.prog x) (E.prog x)) :
    ∀ c ∈ BtiStep.cases E see ks, ∀ (real : Type) [SailReal real],
      SProgPair er S Se S' (c.prog real x) (c.prog real x) := by
  intro c hc real _
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact spair_decodePrefix hocc hsee hinv hsinv hE
  · exact spair_decodePrefix hocc hsee hinv hsinv
      (spair_test_false (fun s h _ => hbti _ h s rfl) (fun s h _ => hbti _ h s rfl) hE)

omit A in
/-- State-invariant decoder lift from case-level `SProgPair` facts. -/
theorem sdecode_pair {form : Form} (d : FormData form) (hl : d.lawful = false) (hstep : d.Step)
    (hcov : ∀ s : State, UserReady form s → ∃ c ∈ d.cases, c.ctx.Holds s.regs)
    {S Se S' : SLab}
    (hctx : ∀ c ∈ d.cases, ∀ s s' : State, SLow S s s' → c.ctx.Holds s.regs →
      c.ctx.Holds s'.regs)
    (real : Type) [SailReal real] (x : d.Fields)
    (hpair : ∀ c ∈ d.cases, SProgPair er S Se S' (c.prog real x) (c.prog real x))
    (pc : Int) {s s' : State}
    (hu : UserReady form s) (hu' : UserReady form s') (hs : SLow S s s') :
    SPairAt er Se S' (fun _ _ => True) (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  obtain ⟨c, hc, hh⟩ := hcov s hu
  have hh' := hctx c hc s s' hs hh
  have hst : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields) (pc : Int)
      (s : State), UserReady form s → c.ctx.Holds s.regs →
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = (c.prog real x).run s := by
    simpa only [FormData.Step, hl, Bool.false_eq_true, ↓reduceIte] using hstep
  unfold SPairAt
  rw [hst c hc real x pc s hu hh, hst c hc real x pc s' hu' hh']
  exact hpair c hc s s' hs

/-- State-invariant SPE sampling tail. -/
theorem spair_speTail {M Se : SLab} (hsys : ∀ l ∈ sysReads, l ∈ M.lab.pub)
    (hinv : ∀ r, M.lab.inv r → M.lab.inv (speGPR r))
    (hsinv : ∀ s : State, M.sinv s → M.sinv { s with regs := speGPR s.regs }) :
    SProgPair er M Se M speTail speTail := by
  have hS : ∀ {s s' : State}, SLow M s s' → SysEq s.regs s'.regs :=
    fun h => sysEq_of_sys (fun l hl => h.1.regs l (hsys l hl))
  unfold speTail
  refine spair_test (fun s s' h => (hS h).inflight)
    (spair_setRegs ?_ (spair_done (SLab.Le.refl _))) (spair_done (SLab.Le.refl _))
  refine slow_setRegs_pub (fun _ => spe_frames) (fun _ => spe_frames)
    (fun s s' h => speGPR_agree (hS h).subclass) (fun l hl => ?_) (fun _ h => h)
    (fun _ h => hinv _ h) (fun _ h => hinv _ h) hsinv hsinv
  by_cases ho : ∃ w ∈ speFp, w.overlaps l = true
  · obtain ⟨w, hw, hov⟩ := ho
    left
    rcases overlaps_eq hov with e | ⟨_, e, _⟩ | ⟨_, e, _⟩
    · exact e ▸ hw
    · subst e; simp [speFp] at hw
    · subst e; simp [speFp] at hw
  · right
    refine ⟨hl, fun w hw => ?_⟩
    cases h : w.overlaps l
    · rfl
    · exact absurd ⟨w, hw, h⟩ ho

/-- State-invariant aligned-GPR load rule (`loadUProg`), carrying `SMemReadPair` and `S.sinv`. -/
theorem spair_loadU {S : SLab} (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5)
    (offset : BitVec 64)
    (hocc : SInvOccIndep S.sinv)
    (hsys : ∀ l ∈ sysReads, l ∈ S.lab.pub)
    (hRn : ∀ s s' : State, Low S.lab s s' → rd64 Rn s.regs = rd64 Rn s'.regs)
    (hinvX : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt v r))
    (hinvS : ∀ r, S.lab.inv r → S.lab.inv (speGPR r))
    (hsinvX : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt v s.regs })
    (hsinvS : ∀ s, S.sinv s → S.sinv { s with regs := speGPR s.regs })
    (hread : SMemReadPair er S)
    (hexc : SPairM er S S S Eq (Call.exc Exc.spAlignmentFault).run
      (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair er S) :
    SProgPair er S S (S.drop (xFp Rt)) (loadUProg dsz regsize signed Rn Rt offset)
      (loadUProg dsz regsize signed Rn Rt offset) := by
  have hS : ∀ {s s' : State}, SLow S s s' → SysEq s.regs s'.regs :=
    fun h => sysEq_of_sys (fun l hl => h.1.regs l (hsys l hl))
  have hsysM : ∀ l ∈ sysReads, l ∈ (S.drop (xFp Rt)).lab.pub := by
    intro l hl
    simp only [SLab.drop, Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true]
    refine ⟨hsys l hl, xFp_misses (fun i e => ?_)⟩
    subst e
    exact absurd hl (by revert i; decide)
  have tail : ∀ base acc, SProgPair er S S (S.drop (xFp Rt))
      (.call (fun _ => Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc))
        fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail)
      (.call (fun _ => Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc))
        fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail) := by
    intro base acc
    refine spair_call (M := S) (V := fun _ _ => True) (fun s s' h => hread _ _ _ s s' h)
      (fun d d' _ => ?_)
    unfold setX
    refine spair_setRegs (M := S.drop (xFp Rt))
      (slow_setRegs (fun _ => x_frames _ _) (fun _ => x_frames _ _)
      (fun l hl => mem_drop hl) (fun _ h => h) (fun _ h => hinvX _ _ h)
      (fun _ h => hinvX _ _ h) (fun s h => hsinvX _ s h) (fun s h => hsinvX _ s h)) ?_
    exact spair_speTail hsysM hinvS hsinvS
  unfold loadUProg accGPRProg
  refine spair_bump hocc (spair_bump hocc (spair_choose hocc
    (fun l s s' h => hundef _ l s s' h) fun D =>
    spair_skip hocc (fun s s' h => accSites_agree (hS h))
      (spair_peek (V := Eq) (fun s s' h => accGPR0_agree (hS h) _ _ _ D) fun acc _ e => ?_)))
  subst e
  unfold baseProg
  split
  · unfold spCheckProg
    have hp : SProgPair er S S (S.drop (xFp Rt)) (.peek (fun r => r.SP_EL0) fun base =>
        .call (fun _ => Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc))
          fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail)
        (.peek (fun r => r.SP_EL0) fun base =>
        .call (fun _ => Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc))
          fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail) :=
      spair_peek (V := Eq) (fun s s' h => (hS h).sp) fun base _ e => e ▸ tail base acc
    exact spair_bump hocc (spair_skip hocc (fun s s' h => by rw [regime0Sites_agree (hS h)])
      (spair_test (fun s s' h => spBad_agree (hS h))
        (spair_call (V := Eq) (fun s s' h => hexc s s' h) fun _ _ _ => hp) hp))
  · exact spair_peek (V := Eq) (fun s s' h => hRn s s' h.1) fun base _ e => e ▸ tail base acc

/-- State-invariant decoder rule for an unsigned-offset load form (`loadUProg`). -/
theorem sloadU_decode_pair {f : Form} (d : FormData f) (hl : d.lawful = false) (hstep : d.Step)
    (E : BtiStep.ExecSpec d.Fields) (see : Int) (ks : List Nat)
    (hc : d.cases = BtiStep.cases E see ks) (Rn Rt : d.Fields → BitVec 5)
    (hE : ∀ x, ∃ a b c o, E.prog x = loadUProg a b c (Rn x) (Rt x) o)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hsys : ∀ l ∈ sysReads, l ∈ pub)
    (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set see s.regs })
    (hsinvS : ∀ s, sinv s → sinv { s with regs := speGPR s.regs })
    (hread : SMemReadPair er ⟨aluLab pub pubMem, sinv⟩)
    (hexc : SPairM er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ⟨aluLab pub pubMem, sinv⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair er ⟨aluLab pub pubMem, sinv⟩)
    (real : Type) [SailReal real] (x : d.Fields)
    (hRn : ∀ hn : (Rn x).toNat < 31, Loc.gpr ⟨(Rn x).toNat, hn⟩ ∈ pub)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := writeX64 (Rt x) v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady f s) (hu' : UserReady f s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp (Rt x))) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  have hxb : ∀ w ∈ xFp (Rt x), ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  have hsb : ∀ w ∈ speFp, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false := by decide
  refine sdecode_pair d hl hstep (fun s hu => hc ▸ BtiStep.covers f E see ks s hu)
    (fun c hc' s s' hs' h => (hc ▸ btiCases_ctx E see ks hf) c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  rw [hc]
  intro c hcm
  refine spair_btiCases (er := er) (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp (Rt x))) E see ks hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames see) see_misses_bti h)
    hsinvSee (fun _ h => h) x ?_ c hcm real
  obtain ⟨a, b, c, o, e⟩ := hE x
  rw [e]
  exact spair_loadU a b c (Rn x) (Rt x) o hocc hsys (rd64_low hRn)
    (fun v _ h => noBti_frames (x_frames _ v) hxb h) (fun _ h => noBti_frames spe_frames hsb h)
    hsinvX hsinvS hread hexc hundef

end IsaWitness.Forms.TwoRun
