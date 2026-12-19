/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Tools.STwoRun
public import IsaWitness.Forms.Interface.STwoRunE
public import IsaWitness.Forms.TwoRun.Load
public import IsaWitness.Forms.TwoRun.SysNs

/-!
# `Forms.TwoRun.SLoad`: state-invariant two-run rule for aligned GPR loads (D1678)

State-invariant counterpart of `Forms.TwoRun.Load`: lifts `loadUProg` and its `BtiStep` decoder
rule to `SLab` / `SPairAt` / `SProgPair` carrying `SMemReadPair` (or a call-scoped read premise in
`spair_loadU_at` / `sloadU_decode_pair_at`) and a `State → Prop` invariant `S.sinv` (such as
`TablesPublic`), preserved across `choiceOcc` updates and register updates (`SEE`, `writeX64 Rt v`,
`speGPR`).

An arbitrary `sinv` can make a standalone load rule vacuous. Each application must
justify both `S.lab.inv` and `S.sinv` on its admissible inputs.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Prog Loc Call Agree Footprint Form FormData
  Undef State UserReady Exc btiFault skipSites)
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

/-- `spair_speTail` asking `SPESampleSubclass` public only when an SPE sample can be in flight
(`SpeIdle`, `Forms.TwoRun.SysNs`). -/
theorem spair_speTail_ns {M Se : SLab} (hsys : ∀ l ∈ sysReadsNs, l ∈ M.lab.pub)
    (hspe : SpeIdle M)
    (hinv : ∀ r, M.lab.inv r → M.lab.inv (speGPR r))
    (hsinv : ∀ s : State, M.sinv s → M.sinv { s with regs := speGPR s.regs }) :
    SProgPair er M Se M speTail speTail := by
  rcases hspe with h | h
  · refine spair_speTail (fun l hl => ?_) hinv hsinv
    rcases sysReads_split l hl with e | e
    · exact e ▸ h
    · exact hsys l e
  · unfold speTail
    exact spair_test_false (fun s _ hs => h s hs) (fun s _ hs => h s hs)
      (spair_done (SLab.Le.refl _))

/-- State-invariant aligned-GPR load rule (`loadUProg`), carrying `SMemReadPair` and `S.sinv`. -/
theorem spair_loadU_ns {S : SLab} (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5)
    (offset : BitVec 64)
    (hocc : SInvOccIndep S.sinv)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ S.lab.pub) (hspe : SpeIdle S)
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
  have hS : ∀ {s s' : State}, SLow S s s' → Agree sysReadsNs s.regs s'.regs :=
    fun h => fun l hl => h.1.regs l (hsys l hl)
  have hsysM : ∀ l ∈ sysReadsNs, l ∈ (S.drop (xFp Rt)).lab.pub := by
    intro l hl
    simp only [SLab.drop, Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true]
    refine ⟨hsys l hl, xFp_misses (fun i e => ?_)⟩
    subst e
    exact absurd hl (by revert i; decide)
  have tail : ∀ base acc, SProgPair er S S (S.drop (xFp Rt))
      (.call (fun _ => Call.mem (Std.Mem.Call.read (base + offset) (dbytes dsz) acc))
        fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail)
      (.call (fun _ => Call.mem (Std.Mem.Call.read (base + offset) (dbytes dsz) acc))
        fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail) := by
    intro base acc
    refine spair_call (M := S) (V := fun _ _ => True) (fun s s' h => hread _ _ _ s s' h)
      (fun d d' _ => ?_)
    unfold setX
    refine spair_setRegs (M := S.drop (xFp Rt))
      (slow_setRegs (fun _ => x_frames _ _) (fun _ => x_frames _ _)
      (fun l hl => mem_drop hl) (fun _ h => h) (fun _ h => hinvX _ _ h)
      (fun _ h => hinvX _ _ h) (fun s h => hsinvX _ s h) (fun s h => hsinvX _ s h)) ?_
    exact spair_speTail_ns hsysM (hspe.drop _) hinvS hsinvS
  unfold loadUProg accGPRProg
  refine spair_bump hocc (spair_bump hocc (spair_choose hocc
    (fun l s s' h => hundef _ l s s' h) fun D =>
    spair_skip hocc (fun s s' h => accSites_agree_ns (hS h))
      (spair_peek (V := Eq) (fun s s' h => accGPR0_agree_ns (hS h) _ _ _ D) fun acc _ e => ?_)))
  subst e
  unfold baseProg
  split
  · unfold spCheckProg
    have hp : SProgPair er S S (S.drop (xFp Rt)) (.peek (fun r => r.SP_EL0) fun base =>
        .call (fun _ => Call.mem (Std.Mem.Call.read (base + offset) (dbytes dsz) acc))
          fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail)
        (.peek (fun r => r.SP_EL0) fun base =>
        .call (fun _ => Call.mem (Std.Mem.Call.read (base + offset) (dbytes dsz) acc))
          fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail) :=
      spair_peek (V := Eq) (fun s s' h => sp_agree_ns (hS h)) fun base _ e => e ▸ tail base acc
    exact spair_bump hocc (spair_skip hocc (fun s s' h => by rw [regime0Sites_agree_ns (hS h)])
      (spair_test (fun s s' h => spBad_agree_ns (hS h))
        (spair_call (V := Eq) (fun s s' h => hexc s s' h) fun _ _ _ => hp) hp))
  · exact spair_peek (V := Eq) (fun s s' h => hRn s s' h.1) fun base _ e => e ▸ tail base acc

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
  apply spair_loadU_ns (hsys := sysNs_of_all hsys)
    (hspe := SpeIdle.of_pub (hsys _ subclass_mem)) <;> assumption

/-- State-invariant decoder rule for an unsigned-offset load form (`loadUProg`). -/
theorem sloadU_decode_pair_ns {f : Form} (d : FormData f) (hl : d.lawful = false)
    (hstep : d.Step)
    (E : BtiStep.ExecSpec d.Fields) (see : Int) (ks : List Nat)
    (hc : d.cases = BtiStep.cases E see ks) (Rn Rt : d.Fields → BitVec 5)
    (hE : ∀ x, ∃ a b c o, E.prog x = loadUProg a b c (Rn x) (Rt x) o)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hspe : SpeIdle ⟨aluLab pub pubMem, sinv⟩)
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
  exact spair_loadU_ns a b c (Rn x) (Rt x) o hocc hsys hspe (rd64_low hRn)
    (fun v _ h => noBti_frames (x_frames _ v) hxb h) (fun _ h => noBti_frames spe_frames hsb h)
    hsinvX hsinvS hread hexc hundef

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
  apply sloadU_decode_pair_ns (hsys := sysNs_of_all hsys)
    (hspe := SpeIdle.of_pub (hsys _ subclass_mem)) <;> assumption

/-! ## Error-relation state-invariant two-run combinators (D1678 WS4, MED-1a)

`SResRelE` / `SPairAtE` / `SProgPairE` mirror `SResRel` / `SPairAt` / `SProgPair` on `.ok`, while
parameterizing `.error` by an arbitrary post-state relation `E : State → State → Prop` (in
addition to `e = e'` and `SameObs er s t s' t'`). This allows the Data Abort fault branch of
`Mem_read` to assert equal error `.User (.Error_ExceptionTaken ())`, equal erased events, equal
`pubMem`, and preserved `TablesPublic` without requiring post-exception `choiceOcc` equality
(which `Exception*Agreement` proves only under `SameNonRegs`). -/

omit A in
theorem SResRelE.prefix {ε α β : Type} {E : State → State → Prop} {S' : SLab} {V : α → β → Prop}
    {s t s' t' : State} {r : EStateM.Result ε State α} {r' : EStateM.Result ε State β}
    (h₁ : SameObs er s t s' t') (h₂ : SResRelE er E S' V t t' r r') :
    SResRelE er E S' V s s' r r' := by
  cases r with
  | ok a t₁ => cases r' with
    | ok b t₂ => exact ⟨h₂.1, h₁.trans h₂.2.1, h₂.2.2⟩
    | error e t₂ => exact h₂.elim
  | error e t₁ => cases r' with
    | ok b t₂ => exact h₂.elim
    | error e' t₂ => exact ⟨h₂.1, h₁.trans h₂.2.1, h₂.2.2⟩

omit A in
theorem SPairAtE.ofSPairAt {ε α β : Type} {Se S' : SLab} {E : State → State → Prop}
    {V : α → β → Prop} {m : EStateM ε State α} {m' : EStateM ε State β} {s s' : State}
    (hE : ∀ t t', SLow Se t t' → E t t')
    (h : SPairAt er Se S' V m m' s s') : SPairAtE er E S' V m m' s s' := by
  unfold SPairAtE SPairAt at *
  cases hm : m s with
  | ok a t => cases hm' : m' s' with
    | ok b t' => rw [hm, hm'] at h; exact h
    | error e t' => rw [hm, hm'] at h; exact h.elim
  | error e t => cases hm' : m' s' with
    | ok b t' => rw [hm, hm'] at h; exact h.elim
    | error e' t' => rw [hm, hm'] at h; exact ⟨h.1, h.2.1, hE _ _ h.2.2⟩

omit A in
theorem SPairAtE.bind {ε α α' β β' : Type} {E : State → State → Prop} {M S' : SLab}
    {V : α → α' → Prop} {W : β → β' → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State α'}
    {k : α → EStateM ε State β} {k' : α' → EStateM ε State β'} {s s' : State}
    (hm : SPairAtE er E M V m m' s s')
    (hk : ∀ a b t t', V a b → SLow M t t' → SPairAtE er E S' W (k a) (k' b) t t') :
    SPairAtE er E S' W (m >>= k) (m' >>= k') s s' := by
  unfold SPairAtE at *
  show SResRelE er E S' W s s' (EStateM.bind m k s) (EStateM.bind m' k' s')
  simp only [EStateM.bind]
  cases h₁ : m s with
  | ok a t => cases h₂ : m' s' with
    | ok b t' =>
      rw [h₁, h₂] at hm
      exact SResRelE.prefix hm.2.1 (hk a b t t' hm.1 hm.2.2)
    | error e t' => rw [h₁, h₂] at hm; exact hm.elim
  | error e t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at hm; exact hm.elim
    | error e' t' => rw [h₁, h₂] at hm; exact hm

omit A in
theorem spairE_bump {S S' : SLab} {E : State → State → Prop}
    (hocc : SInvOccIndep S.sinv) (hE : ∀ t t', SLow S t t' → E t t')
    {site : Nat} {k k' : Prog} (hk : SProgPairE er S E S' k k') :
    SProgPairE er S E S' (.bump site k) (.bump site k') :=
  fun _ _ hs => SPairAtE.bind (SPairAtE.ofSPairAt hE (SPairAt.occLabel hocc site hs))
    (fun _ _ _ _ _ ht => hk _ _ ht)

omit A in
theorem spairE_bumps {S S' : SLab} {E : State → State → Prop}
    (hocc : SInvOccIndep S.sinv) (hE : ∀ t t', SLow S t t' → E t t')
    (ks : List Nat) {p q : Prog} (hp : SProgPairE er S E S' p q) :
    SProgPairE er S E S' (BtiStep.bumps ks p) (BtiStep.bumps ks q) := by
  induction ks with
  | nil => exact hp
  | cons k ks ih => exact spairE_bump hocc hE ih

omit A in
theorem spairE_skip {S S' : SLab} {E : State → State → Prop}
    (hocc : SInvOccIndep S.sinv) (hE : ∀ t t', SLow S t t' → E t t')
    {ks ks' : Regs → List Nat}
    (hks : ∀ s s', SLow S s s' → ks s.regs = ks' s'.regs) {k k' : Prog}
    (hk : SProgPairE er S E S' k k') :
    SProgPairE er S E S' (.skip ks k) (.skip ks' k') := by
  intro s s' hs
  show SPairAtE er E S' _ (skipSites (ks s.regs) >>= fun _ => k.run)
    (skipSites (ks' s'.regs) >>= fun _ => k'.run) s s'
  rw [hks s s' hs]
  exact SPairAtE.bind (SPairAtE.ofSPairAt hE (SPairAt.skipSites hocc _ hs))
    (fun _ _ _ _ _ ht => hk _ _ ht)

omit A in
theorem spairE_choose {S S' : SLab} {E : State → State → Prop}
    (hocc : SInvOccIndep S.sinv) (hE : ∀ t t', SLow S t t' → E t t')
    {α : Type} {site : Nat} {u : Undef α} {k k' : α → Prog}
    (hu : ∀ l s s', SLow S s s' → SPairAt er S S Eq (u.run l) (u.run l) s s')
    (hk : ∀ v, SProgPairE er S E S' (k v) (k' v)) :
    SProgPairE er S E S' (.choose site u k) (.choose site u k') := by
  intro s s' hs
  refine SPairAtE.bind (SPairAtE.ofSPairAt hE (SPairAt.occLabel hocc site hs))
    (fun l l' t t' hl ht => ?_)
  subst hl
  refine SPairAtE.bind (SPairAtE.ofSPairAt hE (hu l t t' ht)) (fun v v' w w' hv hw => ?_)
  subst hv
  exact hk v w w' hw

omit A in
theorem spairE_peek {S S' : SLab} {E : State → State → Prop} {α β : Type}
    {f : Regs → α} {g : Regs → β} {V : α → β → Prop} {k : α → Prog} {l : β → Prog}
    (hv : ∀ s s', SLow S s s' → V (f s.regs) (g s'.regs))
    (hk : ∀ a b, V a b → SProgPairE er S E S' (k a) (l b)) :
    SProgPairE er S E S' (.peek f k) (.peek g l) :=
  fun s s' hs => hk _ _ (hv s s' hs) s s' hs

omit A in
theorem spairE_peek_eq {S S' : SLab} {E : State → State → Prop} {α : Type}
    {f : Regs → α} {k : α → Prog}
    (hf : ∀ s s', SLow S s s' → f s.regs = f s'.regs)
    (hk : ∀ s s', SLow S s s' →
      SPairAtE er E S' (fun _ _ => True) (k (f s.regs)).run (k (f s.regs)).run s s') :
    SProgPairE er S E S' (.peek f k) (.peek f k) := by
  intro s s' hs
  show SPairAtE er E S' _ (k (f s.regs)).run (k (f s'.regs)).run s s'
  rw [← hf s s' hs]
  exact hk s s' hs

omit A in
theorem spairE_test {S S' : SLab} {E : State → State → Prop} {c c' : State → Bool}
    {t e t' e' : Prog}
    (hc : ∀ s s', SLow S s s' → c s = c' s')
    (ht : SProgPairE er S E S' t t') (he : SProgPairE er S E S' e e') :
    SProgPairE er S E S' (.test c t e) (.test c' t' e') := by
  intro s s' hs
  show SPairAtE er E S' _ (if c s then t.run else e.run) (if c' s' then t'.run else e'.run) s s'
  rw [hc s s' hs]
  cases c' s'
  · exact he s s' hs
  · exact ht s s' hs

omit A in
theorem spairE_call {S M S' : SLab} {E : State → State → Prop} {α β : Type}
    {V : α → β → Prop} {c : State → Std.Call α} {c' : State → Std.Call β}
    {k : α → Prog} {l : β → Prog}
    (hc : ∀ s s', SLow S s s' → SPairAtE er E M V (c s).run (c' s').run s s')
    (hk : ∀ a b, V a b → SProgPairE er M E S' (k a) (l b)) :
    SProgPairE er S E S' (.call c k) (.call c' l) := by
  intro s s' hs
  show SPairAtE er E S' _ ((c s).run >>= fun a => (k a).run)
    ((c' s').run >>= fun b => (l b).run) s s'
  exact SPairAtE.bind (hc s s' hs) (fun a b t t' hab ht => hk a b hab t t' ht)

omit A in
theorem spairE_setRegs {S M S' : SLab} {E : State → State → Prop}
    {g g' : State → Regs → Regs} {fp fp' : Footprint} {k k' : Prog}
    (h : ∀ s s', SLow S s s' →
      SLow M { s with regs := g s s.regs } { s' with regs := g' s' s'.regs })
    (hp : SProgPairE er M E S' k k') :
    SProgPairE er S E S' (.setRegs g fp k) (.setRegs g' fp' k') := by
  intro s s' hs
  show SResRelE er E S' _ s s' (k.run { s with regs := g s s.regs })
    (k'.run { s' with regs := g' s' s'.regs })
  exact SResRelE.prefix (SameObs.nil rfl rfl) (hp _ _ (h s s' hs))

theorem spairE_speTail {M : SLab} {E : State → State → Prop}
    (hsys : ∀ l ∈ sysReads, l ∈ M.lab.pub)
    (hinv : ∀ r, M.lab.inv r → M.lab.inv (speGPR r))
    (hsinv : ∀ s : State, M.sinv s → Register.SPESampleInFlight.get s.regs = true →
      M.sinv { s with regs := speGPR s.regs }) :
    SProgPairE er M E M speTail speTail := by
  intro s s' hs
  have hS : SysEq s.regs s'.regs := sysEq_of_sys (fun l hl => hs.1.regs l (hsys l hl))
  unfold speTail
  show SPairAtE er E M _
    (if Register.SPESampleInFlight.get s.regs then (Prog.setRegs (fun _ => speGPR) speFp .done).run
     else Prog.done.run)
    (if Register.SPESampleInFlight.get s'.regs then (Prog.setRegs (fun _ => speGPR) speFp .done).run
     else Prog.done.run) s s'
  have hflEq : Register.SPESampleInFlight.get s.regs = Register.SPESampleInFlight.get s'.regs :=
    hS.inflight
  rw [← hflEq]
  cases hfl : Register.SPESampleInFlight.get s.regs
  · exact ⟨trivial, SameObs.nil rfl rfl, hs⟩
  · have hfl' : Register.SPESampleInFlight.get s'.regs = true := hflEq.symm.trans hfl
    have hupd : SLow M { s with regs := speGPR s.regs } { s' with regs := speGPR s'.regs } :=
      ⟨(slow_setRegs_pub (S := SLab.ofLab M.lab) (M := SLab.ofLab M.lab)
        (fun _ => spe_frames) (fun _ => spe_frames)
        (fun a b h => speGPR_agree (sysEq_of_sys (fun l hl => h.1.regs l (hsys l hl))).subclass)
        (fun l hl => by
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
            · exact absurd ⟨w, hw, h⟩ ho)
        (fun _ h => h) (fun _ h => hinv _ h) (fun _ h => hinv _ h)
        (fun _ _ => trivial) (fun _ _ => trivial) s s' ⟨hs.1, trivial, trivial⟩).1,
        hsinv s hs.2.1 hfl, hsinv s' hs.2.2 hfl'⟩
    exact SResRelE.prefix (SameObs.nil rfl rfl) ⟨trivial, SameObs.nil rfl rfl, hupd⟩

/-- `spairE_speTail` asking `SPESampleSubclass` public only when an SPE sample can be in flight
(`SpeIdle`). -/
theorem spairE_speTail_ns {M : SLab} {E : State → State → Prop}
    (hsys : ∀ l ∈ sysReadsNs, l ∈ M.lab.pub) (hspe : SpeIdle M)
    (hinv : ∀ r, M.lab.inv r → M.lab.inv (speGPR r))
    (hsinv : ∀ s : State, M.sinv s → Register.SPESampleInFlight.get s.regs = true →
      M.sinv { s with regs := speGPR s.regs }) :
    SProgPairE er M E M speTail speTail := by
  rcases hspe with h | h
  · refine spairE_speTail (fun l hl => ?_) hinv hsinv
    rcases sysReads_split l hl with e | e
    · exact e ▸ h
    · exact hsys l e
  · intro s s' hs
    unfold speTail
    show SPairAtE er E M _
      (if Register.SPESampleInFlight.get s.regs then
        (Prog.setRegs (fun _ => speGPR) speFp .done).run else Prog.done.run)
      (if Register.SPESampleInFlight.get s'.regs then
        (Prog.setRegs (fun _ => speGPR) speFp .done).run else Prog.done.run) s s'
    rw [h s hs.2.1, h s' hs.2.2]
    exact ⟨trivial, SameObs.nil rfl rfl, hs⟩

/-- Call-scoped state-invariant aligned-GPR load rule with parameterized error relation `E`:
requires the memory-read pairing only at the load's actual width `dbytes dsz`, descriptor
`accGPR0 .MemOp_LOAD false false (Rn != 31#5)`, and effective address. -/
theorem spair_loadU_at_ns {S : SLab} {E : State → State → Prop} (dsz regsize : Nat)
    (signed : Bool)
    (Rn Rt : BitVec 5) (offset : BitVec 64)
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
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false (Rn != 31#5) D r) →
      ∀ s s' : State, SLow S s s' →
        va = (if Rn.toNat = 31 then s.regs.SP_EL0 else rd64 Rn s.regs) + offset →
        SPairAtE er E S (fun _ _ => True)
          (Std.Call.mem (Std.Mem.Call.read va (dbytes dsz) acc)).run
          (Std.Call.mem (Std.Mem.Call.read va (dbytes dsz) acc)).run s s')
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
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false (Rn != 31#5) D r) →
      ∀ s s' : State, SLow S s s' →
        base = (if Rn.toNat = 31 then s.regs.SP_EL0 else rd64 Rn s.regs) →
        SPairAtE er E (S.drop (xFp Rt)) (fun _ _ => True)
          (Prog.call (fun _ => Std.Call.mem (Std.Mem.Call.read (base + offset) (dbytes dsz) acc))
            fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail).run
          (Prog.call (fun _ => Std.Call.mem (Std.Mem.Call.read (base + offset) (dbytes dsz) acc))
            fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail).run
          s s' := by
    intro base acc hacc s s' hs hbase
    show SPairAtE er E (S.drop (xFp Rt)) _
      ((Std.Call.mem (Std.Mem.Call.read (base + offset) (dbytes dsz) acc)).run >>= fun d =>
        (setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail).run)
      ((Std.Call.mem (Std.Mem.Call.read (base + offset) (dbytes dsz) acc)).run >>= fun d =>
        (setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail).run) s s'
    exact SPairAtE.bind (hread (base + offset) acc hacc s s' hs (by rw [hbase]))
      (fun d d' u u' _ hu => hcont d d' u u' hu)
  unfold loadUProg accGPRProg
  refine spairE_bump hocc hE (spairE_bump hocc hE (spairE_choose hocc hE
    (fun l s s' h => hundef _ l s s' h) fun D =>
    spairE_skip hocc hE (fun s s' h => accSites_agree_ns (hS h))
      (spairE_peek
        (V := fun a b => a = b ∧ ∃ r, a = accGPR0 .MemOp_LOAD false false (Rn != 31#5) D r)
        (fun s s' h => ⟨accGPR0_agree_ns (hS h) _ _ _ D, s.regs, rfl⟩)
        (fun acc _ ⟨e, r, hacc⟩ => ?_))))
  subst e
  unfold baseProg
  split
  · rename_i hsp
    unfold spCheckProg
    have hp : SProgPairE er S E (S.drop (xFp Rt)) (.peek (fun r => r.SP_EL0) fun base =>
        .call (fun _ => Std.Call.mem (Std.Mem.Call.read (base + offset) (dbytes dsz) acc))
          fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail)
        (.peek (fun r => r.SP_EL0) fun base =>
        .call (fun _ => Std.Call.mem (Std.Mem.Call.read (base + offset) (dbytes dsz) acc))
          fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail) :=
      spairE_peek_eq (fun s s' h => sp_agree_ns (hS h))
        (fun s s' hs => tail s.regs.SP_EL0 acc ⟨D, r, hacc⟩ s s' hs (by simp [hsp]))
    exact spairE_bump hocc hE (spairE_skip hocc hE
      (fun s s' h => by rw [regime0Sites_agree_ns (hS h)])
      (spairE_test (fun s s' h => spBad_agree_ns (hS h))
        (spairE_call (V := Eq)
          (fun s s' h => SPairAtE.ofSPairAt hE (hexc s s' h)) fun _ _ _ => hp) hp))
  · rename_i hsp
    exact spairE_peek_eq (fun s s' h => hRn s s' h.1)
      (fun s s' hs => tail (rd64 Rn s.regs) acc ⟨D, r, hacc⟩ s s' hs (by simp [hsp]))

/-- Call-scoped state-invariant aligned-GPR load rule with parameterized error relation `E`:
requires the memory-read pairing only at the load's actual width `dbytes dsz`, descriptor
`accGPR0 .MemOp_LOAD false false (Rn != 31#5)`, and effective address. -/
theorem spair_loadU_at {S : SLab} {E : State → State → Prop} (dsz regsize : Nat) (signed : Bool)
    (Rn Rt : BitVec 5) (offset : BitVec 64)
    (hocc : SInvOccIndep S.sinv)
    (hE : ∀ t t', SLow S t t' → E t t')
    (hsys : ∀ l ∈ sysReads, l ∈ S.lab.pub)
    (hRn : ∀ s s' : State, Low S.lab s s' → rd64 Rn s.regs = rd64 Rn s'.regs)
    (hinvX : ∀ v r, S.lab.inv r → S.lab.inv (writeX64 Rt v r))
    (hinvS : ∀ r, S.lab.inv r → S.lab.inv (speGPR r))
    (hsinvX : ∀ v s, S.sinv s → S.sinv { s with regs := writeX64 Rt v s.regs })
    (hsinvS : ∀ s, S.sinv s → Register.SPESampleInFlight.get s.regs = true →
      S.sinv { s with regs := speGPR s.regs })
    (hread : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false (Rn != 31#5) D r) →
      ∀ s s' : State, SLow S s s' →
        va = (if Rn.toNat = 31 then s.regs.SP_EL0 else rd64 Rn s.regs) + offset →
        SPairAtE er E S (fun _ _ => True)
          (Std.Call.mem (Std.Mem.Call.read va (dbytes dsz) acc)).run
          (Std.Call.mem (Std.Mem.Call.read va (dbytes dsz) acc)).run s s')
    (hexc : SPairM er S S S Eq (Std.Call.exc Exc.spAlignmentFault).run
      (Std.Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair er S) :
    SProgPairE er S E (S.drop (xFp Rt)) (loadUProg dsz regsize signed Rn Rt offset)
      (loadUProg dsz regsize signed Rn Rt offset) := by
  apply spair_loadU_at_ns (hsys := sysNs_of_all hsys)
    (hspe := SpeIdle.of_pub (hsys _ subclass_mem)) <;> assumption

/-- Call-scoped state-invariant decoder rule for an unsigned-offset load form (`loadUProg`),
with parameterized error relation `E`. -/
theorem sloadU_decode_pair_at_ns {f : Form} (d : FormData f) (hl : d.lawful = false)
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
    (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set see s.regs })
    (hsinvS : ∀ s, sinv s → Register.SPESampleInFlight.get s.regs = true →
      sinv { s with regs := speGPR s.regs })
    (real : Type) [SailReal real] (x : d.Fields)
    (hread : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false (Rn x != 31#5) D r) →
      ∀ s s' : State, SLow ⟨aluLab pub pubMem, sinv⟩ s s' →
        va = (if (Rn x).toNat = 31 then s.regs.SP_EL0 else rd64 (Rn x) s.regs) + offset x →
        SPairAtE er Err ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
          (Std.Call.mem (Std.Mem.Call.read va (dbytes (dsz x)) acc)).run
          (Std.Call.mem (Std.Mem.Call.read va (dbytes (dsz x)) acc)).run s s')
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
    exact spair_loadU_at_ns (dsz x) b cg (Rn x) (Rt x) (offset x) hocc hErr hsys hspe (rd64_low hRn)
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

/-- Call-scoped state-invariant decoder rule for an unsigned-offset load form (`loadUProg`),
with parameterized error relation `E`. -/
theorem sloadU_decode_pair_at {f : Form} (d : FormData f) (hl : d.lawful = false) (hstep : d.Step)
    (Ex : BtiStep.ExecSpec d.Fields) (see : Int) (ks : List Nat)
    (hc : d.cases = BtiStep.cases Ex see ks) (Rn Rt : d.Fields → BitVec 5)
    (dsz : d.Fields → Nat) (offset : d.Fields → BitVec 64)
    (hE : ∀ x, ∃ b c, Ex.prog x = loadUProg (dsz x) b c (Rn x) (Rt x) (offset x))
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    {Err : State → State → Prop}
    (hErr : ∀ t t', SLow ⟨aluLab pub pubMem, sinv⟩ t t' → Err t t')
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hsys : ∀ l ∈ sysReads, l ∈ pub)
    (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set see s.regs })
    (hsinvS : ∀ s, sinv s → Register.SPESampleInFlight.get s.regs = true →
      sinv { s with regs := speGPR s.regs })
    (real : Type) [SailReal real] (x : d.Fields)
    (hread : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = accGPR0 .MemOp_LOAD false false (Rn x != 31#5) D r) →
      ∀ s s' : State, SLow ⟨aluLab pub pubMem, sinv⟩ s s' →
        va = (if (Rn x).toNat = 31 then s.regs.SP_EL0 else rd64 (Rn x) s.regs) + offset x →
        SPairAtE er Err ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
          (Std.Call.mem (Std.Mem.Call.read va (dbytes (dsz x)) acc)).run
          (Std.Call.mem (Std.Mem.Call.read va (dbytes (dsz x)) acc)).run s s')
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
  apply sloadU_decode_pair_at_ns (hsys := sysNs_of_all hsys)
    (hspe := SpeIdle.of_pub (hsys _ subclass_mem)) <;> assumption

end IsaWitness.Forms.TwoRun
