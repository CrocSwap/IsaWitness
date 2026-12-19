/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SAluShift
public import IsaWitness.Forms.LogicalImm.Table0
public import IsaWitness.Forms.Conditional.Table0
public import IsaWitness.Forms.AddSubCarry.Table0

/-!
# `Forms.TwoRun.SFlagsCond`: state-invariant taint rules for logical-immediate, conditional and
carry forms (D1760 B1-WS5)

State-invariant (`SLab` / `SPairAt`) taint-propagating two-run rules. Operands may be secret: the
written footprint (`Rd`, and `NZCV` for the flag-setting forms) leaves the public set.

* LogicalImm: `AND`, `ANDS` (`TST`), `ORR`, `EOR` (immediate).
* Conditional: `CSEL`, `CSINC`, `CSINV`, `CSNEG`, `CCMP`/`CCMN` (register and immediate). The
  condition may be secret, so the two runs may take different branches; the SPE sample record
  (which holds the taken bit) leaves the public set with the result (`condFp`).
* AddSubCarry: `ADC`, `ADCS`, `SBC`, `SBCS` (the carry may be secret).
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Prog Loc Footprint Form FormData State UserReady)
open IsaWitness.ModelIface LdstKit Regime BtiStep
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

variable [A : Facts] {er : Event → Event}

/-! ## LogicalImm (`AND`, `ANDS`, `ORR`, `EOR` immediate) -/

omit A in
theorem logicalImm_fp_misses_bti (sf : Bool) (d : BitVec 5) :
    ∀ w ∈ Forms.LogicalImm.resultFootprint sf d, ∀ l ∈ BtiStep.btiReads,
      w.overlaps l = false := by
  intro w hw l hl
  simp only [BtiStep.btiReads, List.mem_cons, List.not_mem_nil, or_false] at hl
  unfold Forms.LogicalImm.resultFootprint Forms.AddSubImm.dstFootprint at hw
  cases sf <;> by_cases hd : d.toNat < 31 <;>
    simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
      List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    (try rcases hw with rfl | rfl) <;> (try subst hw) <;>
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem spair_logicalImm (op : LogicalOp) (sf : Bool) (x : Forms.MaskImmediate.Fields)
    {S : SLab} (hocc : SInvOccIndep S.sinv)
    (hinvR : ∀ {n : Nat} (m : BitVec n) r, S.lab.inv r →
      S.lab.inv (Forms.LogicalImm.resultRegs op sf x.Rd x.Rn m r))
    (hsinvR : ∀ {n : Nat} (m : BitVec n) s, S.sinv s →
      S.sinv { s with regs := Forms.LogicalImm.resultRegs op sf x.Rd x.Rn m s.regs }) :
    SProgPair er S S (S.drop (Forms.LogicalImm.resultFootprint sf x.Rd))
      (Forms.LogicalImm.execProg op sf x) (Forms.LogicalImm.execProg op sf x) := by
  unfold Forms.LogicalImm.execProg
  split
  · exact spair_raise_const (SLab.Le.refl _)
  · split
    · exact spair_raise_const (SLab.Le.refl _)
    · refine spair_bump hocc ?_
      exact spair_setRegs_taint (Forms.LogicalImm.resultFrames op sf x.Rd x.Rn _)
        (fun r hr => hinvR _ r hr) (fun s hs => hsinvR _ s hs)

theorem sandImm_decode_pair (hstep : Forms.LogicalImm.And.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.LogicalImm.And.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.MaskImmediate.Fields)
    (hsinvR : ∀ {n : Nat} (m : BitVec n) s, sinv s →
      sinv { s with regs :=
        Forms.LogicalImm.resultRegs LogicalOp.LogicalOp_AND false x.Rd x.Rn m s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.LogicalImm.And.form s)
    (hu' : UserReady Forms.LogicalImm.And.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Forms.LogicalImm.resultFootprint false x.Rd))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.LogicalImm.And.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.LogicalImm.And.data.encode x)) s s' := by
  refine sdecode_pair Forms.LogicalImm.And.data rfl hstep
    (fun s _ => GuardedBtiStep.covers Forms.LogicalImm.And.form _ _ _ s)
    (fun c hc' s s' hs' h => guardedBtiCases_ctx _ _ _ _ hf c hc' _ rfl s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_guardedBtiCases (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop
      (Forms.LogicalImm.resultFootprint false x.Rd))
    (Forms.LogicalImm.execSpec LogicalOp.LogicalOp_AND false)
    Forms.LogicalImm.rejectsBeforeBti Forms.LogicalImm.And.form.seeIndex
    [3944, 3945, 3946] hocc (SLab.Le.refl _)
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
    hsinvSee (fun _ h => h) x
    (spair_logicalImm LogicalOp.LogicalOp_AND false x (S := ⟨aluLab pub pubMem, sinv⟩) hocc
      (fun m _ h => noBti_frames (Forms.LogicalImm.resultFrames _ _ _ _ m)
        (logicalImm_fp_misses_bti _ _) h) hsinvR) c hcm real

theorem sandsImm_decode_pair (hstep : Forms.LogicalImm.Ands.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.LogicalImm.Ands.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.MaskImmediate.Fields)
    (hsinvR : ∀ {n : Nat} (m : BitVec n) s, sinv s →
      sinv { s with regs :=
        Forms.LogicalImm.resultRegs LogicalOp.LogicalOp_AND true x.Rd x.Rn m s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.LogicalImm.Ands.form s)
    (hu' : UserReady Forms.LogicalImm.Ands.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Forms.LogicalImm.resultFootprint true x.Rd))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.LogicalImm.Ands.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.LogicalImm.Ands.data.encode x)) s s' := by
  refine sdecode_pair Forms.LogicalImm.Ands.data rfl hstep
    (fun s _ => GuardedBtiStep.covers Forms.LogicalImm.Ands.form _ _ _ s)
    (fun c hc' s s' hs' h => guardedBtiCases_ctx _ _ _ _ hf c hc' _ rfl s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_guardedBtiCases (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop
      (Forms.LogicalImm.resultFootprint true x.Rd))
    (Forms.LogicalImm.execSpec LogicalOp.LogicalOp_AND true)
    Forms.LogicalImm.rejectsBeforeBti Forms.LogicalImm.Ands.form.seeIndex
    [3947, 3948, 3949] hocc (SLab.Le.refl _)
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
    hsinvSee (fun _ h => h) x
    (spair_logicalImm LogicalOp.LogicalOp_AND true x (S := ⟨aluLab pub pubMem, sinv⟩) hocc
      (fun m _ h => noBti_frames (Forms.LogicalImm.resultFrames _ _ _ _ m)
        (logicalImm_fp_misses_bti _ _) h) hsinvR) c hcm real

theorem sorrImm_decode_pair (hstep : Forms.LogicalImm.Orr.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.LogicalImm.Orr.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.MaskImmediate.Fields)
    (hsinvR : ∀ {n : Nat} (m : BitVec n) s, sinv s →
      sinv { s with regs :=
        Forms.LogicalImm.resultRegs LogicalOp.LogicalOp_ORR false x.Rd x.Rn m s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.LogicalImm.Orr.form s)
    (hu' : UserReady Forms.LogicalImm.Orr.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Forms.LogicalImm.resultFootprint false x.Rd))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.LogicalImm.Orr.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.LogicalImm.Orr.data.encode x)) s s' := by
  refine sdecode_pair Forms.LogicalImm.Orr.data rfl hstep
    (fun s _ => GuardedBtiStep.covers Forms.LogicalImm.Orr.form _ _ _ s)
    (fun c hc' s s' hs' h => guardedBtiCases_ctx _ _ _ _ hf c hc' _ rfl s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_guardedBtiCases (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop
      (Forms.LogicalImm.resultFootprint false x.Rd))
    (Forms.LogicalImm.execSpec LogicalOp.LogicalOp_ORR false)
    Forms.LogicalImm.rejectsBeforeBti Forms.LogicalImm.Orr.form.seeIndex
    [3953, 3954, 3955] hocc (SLab.Le.refl _)
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
    hsinvSee (fun _ h => h) x
    (spair_logicalImm LogicalOp.LogicalOp_ORR false x (S := ⟨aluLab pub pubMem, sinv⟩) hocc
      (fun m _ h => noBti_frames (Forms.LogicalImm.resultFrames _ _ _ _ m)
        (logicalImm_fp_misses_bti _ _) h) hsinvR) c hcm real

theorem seorImm_decode_pair (hstep : Forms.LogicalImm.Eor.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.LogicalImm.Eor.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.MaskImmediate.Fields)
    (hsinvR : ∀ {n : Nat} (m : BitVec n) s, sinv s →
      sinv { s with regs :=
        Forms.LogicalImm.resultRegs LogicalOp.LogicalOp_EOR false x.Rd x.Rn m s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.LogicalImm.Eor.form s)
    (hu' : UserReady Forms.LogicalImm.Eor.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Forms.LogicalImm.resultFootprint false x.Rd))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.LogicalImm.Eor.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.LogicalImm.Eor.data.encode x)) s s' := by
  refine sdecode_pair Forms.LogicalImm.Eor.data rfl hstep
    (fun s _ => GuardedBtiStep.covers Forms.LogicalImm.Eor.form _ _ _ s)
    (fun c hc' s s' hs' h => guardedBtiCases_ctx _ _ _ _ hf c hc' _ rfl s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_guardedBtiCases (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop
      (Forms.LogicalImm.resultFootprint false x.Rd))
    (Forms.LogicalImm.execSpec LogicalOp.LogicalOp_EOR false)
    Forms.LogicalImm.rejectsBeforeBti Forms.LogicalImm.Eor.form.seeIndex
    [3950, 3951, 3952] hocc (SLab.Le.refl _)
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
    hsinvSee (fun _ h => h) x
    (spair_logicalImm LogicalOp.LogicalOp_EOR false x (S := ⟨aluLab pub pubMem, sinv⟩) hocc
      (fun m _ h => noBti_frames (Forms.LogicalImm.resultFrames _ _ _ _ m)
        (logicalImm_fp_misses_bti _ _) h) hsinvR) c hcm real


/-! ## Conditional (`CSEL`, `CSINC`, `CSINV`, `CSNEG`, `CCMP`, `CCMN` register and immediate)

The condition reads `NZCV`, which may be secret: both runs may take different branches. Every
branch writes inside `condFp` (the form's footprint and the SPE sample record), so all four branch
pairings land in `S.drop (condFp op x)`. -/

/-- The footprint of a conditional form: its result (`Rd`, or `NZCV`) and the SPE sample record
(the record holds the taken bit, so it depends on the condition). -/
@[expose] def condFp (op : Forms.Conditional.Operation) (x : Forms.Conditional.Operands) :
    Footprint :=
  Forms.Conditional.footprint op x ++ Forms.Conditional.sampleFootprint

omit A in
theorem spair_setRegs_left {S M Se S' : SLab} {g : State → Regs → Regs} {fp : Footprint}
    {k k' : Prog}
    (hg : ∀ s s', SLow S s s' → SLow M { s with regs := g s s.regs } s')
    (hk : SProgPair er M Se S' k k') :
    SProgPair er S Se S' (.setRegs g fp k) k' := by
  intro s s' hs
  show SResRel er Se S' _ s s' (k.run { s with regs := g s s.regs }) (k'.run s')
  exact SResRel.prefix (SameObs.nil rfl rfl) (hk _ _ (hg s s' hs))

omit A in
theorem spair_setRegs_right {S M Se S' : SLab} {g : State → Regs → Regs} {fp : Footprint}
    {k k' : Prog}
    (hg : ∀ s s', SLow S s s' → SLow M s { s' with regs := g s' s'.regs })
    (hk : SProgPair er M Se S' k k') :
    SProgPair er S Se S' k (.setRegs g fp k') := by
  intro s s' hs
  show SResRel er Se S' _ s s' (k.run s) (k'.run { s' with regs := g s' s'.regs })
  exact SResRel.prefix (SameObs.nil rfl rfl) (hk _ _ (hg s s' hs))

omit A in
theorem cond_fp_misses_bti (op : Forms.Conditional.Operation) (x : Forms.Conditional.Operands) :
    ∀ w ∈ Forms.Conditional.footprint op x, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false := by
  intro w hw l hl
  simp only [BtiStep.btiReads, List.mem_cons, List.not_mem_nil, or_false] at hl
  cases op <;> simp only [Forms.Conditional.footprint] at hw
  · split at hw
    · simp only [List.mem_singleton] at hw
      subst hw
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp at hw
  all_goals
    simp only [List.mem_singleton] at hw
    subst hw
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit A in
theorem sample_fp_misses_bti :
    ∀ w ∈ Forms.Conditional.sampleFootprint, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false := by
  intro w hw l hl
  simp only [BtiStep.btiReads, Forms.Conditional.sampleFootprint, List.mem_cons,
    List.not_mem_nil, or_false] at hl hw
  rcases hw with rfl | rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

section cond
variable {S : SLab}

omit A in
private theorem regmap_set_self' {κ α : Type} [DecidableEq κ] (f : RegMap κ α) (k : κ) :
    RegMap.set f k (f k) = f := by
  funext k'; simp only [RegMap.set]; split <;> simp_all

omit A in
private theorem sample_id_frames : Forms.Conditional.sampleFootprint.Frames (fun r => r) := by
  intro r
  simp only [Footprint.restore, Forms.Conditional.sampleFootprint, List.foldl_cons,
    List.foldl_nil, Loc.copy, regmap_set_self']

private theorem spair_condSample (ws : Footprint)
    (hsub : ∀ w ∈ Forms.Conditional.sampleFootprint, w ∈ ws)
    (hinvS : ∀ t r, S.lab.inv r → S.lab.inv (Forms.Conditional.recordSample t r))
    (hsinvS : ∀ t s, S.sinv s →
      S.sinv { s with regs := Forms.Conditional.recordSample t s.regs })
    (t t' : Bool) :
    SProgPair er (S.drop ws) S (S.drop ws) (Forms.Conditional.sampleProg t)
      (Forms.Conditional.sampleProg t') := by
  have hpub : ∀ l ∈ (S.drop ws).lab.pub, l ∈ (S.drop ws).lab.pub ∧
      ∀ w ∈ Forms.Conditional.sampleFootprint, w.overlaps l = false :=
    fun l hl => ⟨hl, fun w hw => (mem_drop (L := S.lab) (ws := ws) hl).2 w (hsub w hw)⟩
  have hid : ∀ s : State, (S.drop ws).sinv s → (S.drop ws).sinv { s with regs := s.regs } :=
    fun _ h => h
  unfold Forms.Conditional.sampleProg
  refine spair_test_any ?_ ?_ ?_ (spair_done (SLab.Le.refl _))
  · exact spair_setRegs (M := S.drop ws)
      (slow_setRegs (fun _ => Forms.Conditional.sample_frames t)
        (fun _ => Forms.Conditional.sample_frames t') hpub (fun _ h => h)
        (fun _ h => hinvS t _ h) (fun _ h => hinvS t' _ h) (fun s h => hsinvS t s h)
        (fun s h => hsinvS t' s h))
      (spair_done (SLab.Le.refl _))
  · exact spair_setRegs_left (M := S.drop ws)
      (fun s s' hs => slow_setRegs (g := fun _ => Forms.Conditional.recordSample t)
        (g' := fun _ r => r) (fun _ => Forms.Conditional.sample_frames t)
        (fun _ => sample_id_frames) hpub (fun _ h => h)
        (fun _ h => hinvS t _ h) (fun _ h => h) (fun s h => hsinvS t s h) hid s s' hs)
      (spair_done (SLab.Le.refl _))
  · exact spair_setRegs_right (M := S.drop ws)
      (fun s s' hs => slow_setRegs (g := fun _ r => r)
        (g' := fun _ => Forms.Conditional.recordSample t') (fun _ => sample_id_frames)
        (fun _ => Forms.Conditional.sample_frames t') hpub (fun _ h => h)
        (fun _ h => h) (fun _ h => hinvS t' _ h) hid (fun s h => hsinvS t' s h) s s' hs)
      (spair_done (SLab.Le.refl _))

private theorem spair_condBranch (op : Forms.Conditional.Operation)
    (x : Forms.Conditional.Operands)
    (hinvU : ∀ t r, S.lab.inv r → S.lab.inv (Forms.Conditional.update op t x r))
    (hsinvU : ∀ t s, S.sinv s →
      S.sinv { s with regs := Forms.Conditional.update op t x s.regs })
    (hinvS : ∀ t r, S.lab.inv r → S.lab.inv (Forms.Conditional.recordSample t r))
    (hsinvS : ∀ t s, S.sinv s →
      S.sinv { s with regs := Forms.Conditional.recordSample t s.regs })
    (t t' : Bool) :
    SProgPair er S S (S.drop (condFp op x)) (Forms.Conditional.branchProg op t x)
      (Forms.Conditional.branchProg op t' x) := by
  unfold Forms.Conditional.branchProg
  exact spair_setRegs (M := S.drop (condFp op x))
    (slow_setRegs (fun _ => Forms.Conditional.update_frames op t x)
      (fun _ => Forms.Conditional.update_frames op t' x)
      (fun l hl => ⟨(mem_drop (L := S.lab) hl).1,
        fun w hw => (mem_drop (L := S.lab) hl).2 w (List.mem_append_left _ hw)⟩)
      (fun _ h => h) (fun _ h => hinvU t _ h) (fun _ h => hinvU t' _ h)
      (fun s h => hsinvU t s h) (fun s h => hsinvU t' s h))
    (spair_condSample (condFp op x) (fun w hw => List.mem_append_right _ hw) hinvS hsinvS t t')

/-- The taint rule for a conditional form: from `S` to `S` minus `condFp`, whatever branch each
run takes. -/
theorem spair_conditional (op : Forms.Conditional.Operation) (x : Forms.Conditional.Operands)
    (hocc : SInvOccIndep S.sinv)
    (hinvU : ∀ t r, S.lab.inv r → S.lab.inv (Forms.Conditional.update op t x r))
    (hsinvU : ∀ t s, S.sinv s →
      S.sinv { s with regs := Forms.Conditional.update op t x s.regs })
    (hinvS : ∀ t r, S.lab.inv r → S.lab.inv (Forms.Conditional.recordSample t r))
    (hsinvS : ∀ t s, S.sinv s →
      S.sinv { s with regs := Forms.Conditional.recordSample t s.regs }) :
    SProgPair er S S (S.drop (condFp op x)) (Forms.Conditional.execProg op x)
      (Forms.Conditional.execProg op x) := by
  unfold Forms.Conditional.execProg
  exact spair_bumps hocc _ (spair_test_any
    (spair_condBranch op x hinvU hsinvU hinvS hsinvS true true)
    (spair_condBranch op x hinvU hsinvU hinvS hsinvS true false)
    (spair_condBranch op x hinvU hsinvU hinvS hsinvS false true)
    (spair_condBranch op x hinvU hsinvU hinvS hsinvS false false))

end cond

/-- The decoder-level rule for a conditional form, over its `FormData`. -/
theorem scond_decode_pair {form : Form} (d : FormData form) (op : Forms.Conditional.Operation)
    (opnds : d.Fields → Forms.Conditional.Operands)
    (hcases : d.cases =
      BtiStep.cases (Forms.Conditional.execSpec op opnds) form.seeIndex [])
    (hl : d.lawful = false) (hstep : d.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : d.Fields)
    (hsinvU : ∀ t s, sinv s →
      sinv { s with regs := Forms.Conditional.update op t (opnds x) s.regs })
    (hsinvS : ∀ t s, sinv s →
      sinv { s with regs := Forms.Conditional.recordSample t s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady form s) (hu' : UserReady form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (condFp op (opnds x))) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  refine sdecode_pair d hl hstep
    (fun s hu => by rw [hcases]; exact BtiStep.covers form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c (by rw [hcases] at hc'; exact hc') s s'
      hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  rw [hcases] at hcm
  exact spair_btiCases (S := ⟨aluLab pub pubMem, sinv⟩) (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (condFp op (opnds x)))
    (Forms.Conditional.execSpec op opnds) _ [] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
    hsinvSee (fun _ h => h) x
    (spair_conditional op (opnds x) (S := ⟨aluLab pub pubMem, sinv⟩) hocc
      (fun t _ h => noBti_frames (Forms.Conditional.update_frames op t _)
        (cond_fp_misses_bti op _) h) hsinvU
      (fun t _ h => noBti_frames (Forms.Conditional.sample_frames t) sample_fp_misses_bti h)
      hsinvS) c hcm real


section condForms
open Forms.Conditional

/-- `CSEL`: the decoder-level taint rule (`scond_decode_pair` at this form). -/
theorem scsel_decode_pair (hstep : Csel.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set Csel.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Csel.Fields)
    (hsinvU : ∀ t s, sinv s →
      sinv { s with regs := update (.select false false) t (Csel.operands x) s.regs })
    (hsinvS : ∀ t s, sinv s → sinv { s with regs := recordSample t s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Csel.form s) (hu' : UserReady Csel.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (condFp (.select false false) (Csel.operands x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Csel.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Csel.data.encode x)) s s' :=
  scond_decode_pair Csel.data (.select false false) Csel.operands
    rfl rfl hstep hf hocc hsinvSee real x
    hsinvU hsinvS pc hu hu' hs

/-- `CSINC`: the decoder-level taint rule (`scond_decode_pair` at this form). -/
theorem scsinc_decode_pair (hstep : Csinc.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set Csinc.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Csinc.Fields)
    (hsinvU : ∀ t s, sinv s →
      sinv { s with regs := update (.select true false) t (Csinc.operands x) s.regs })
    (hsinvS : ∀ t s, sinv s → sinv { s with regs := recordSample t s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Csinc.form s) (hu' : UserReady Csinc.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (condFp (.select true false) (Csinc.operands x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Csinc.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Csinc.data.encode x)) s s' :=
  scond_decode_pair Csinc.data (.select true false) Csinc.operands
    rfl rfl hstep hf hocc hsinvSee real x
    hsinvU hsinvS pc hu hu' hs

/-- `CSINV`: the decoder-level taint rule (`scond_decode_pair` at this form). -/
theorem scsinv_decode_pair (hstep : Csinv.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set Csinv.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Csinv.Fields)
    (hsinvU : ∀ t s, sinv s →
      sinv { s with regs := update (.select false true) t (Csinv.operands x) s.regs })
    (hsinvS : ∀ t s, sinv s → sinv { s with regs := recordSample t s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Csinv.form s) (hu' : UserReady Csinv.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (condFp (.select false true) (Csinv.operands x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Csinv.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Csinv.data.encode x)) s s' :=
  scond_decode_pair Csinv.data (.select false true) Csinv.operands
    rfl rfl hstep hf hocc hsinvSee real x
    hsinvU hsinvS pc hu hu' hs

/-- `CSNEG`: the decoder-level taint rule (`scond_decode_pair` at this form). -/
theorem scsneg_decode_pair (hstep : Csneg.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set Csneg.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Csneg.Fields)
    (hsinvU : ∀ t s, sinv s →
      sinv { s with regs := update (.select true true) t (Csneg.operands x) s.regs })
    (hsinvS : ∀ t s, sinv s → sinv { s with regs := recordSample t s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Csneg.form s) (hu' : UserReady Csneg.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (condFp (.select true true) (Csneg.operands x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Csneg.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Csneg.data.encode x)) s s' :=
  scond_decode_pair Csneg.data (.select true true) Csneg.operands
    rfl rfl hstep hf hocc hsinvSee real x
    hsinvU hsinvS pc hu hu' hs

/-- `CCMPREG`: the decoder-level taint rule (`scond_decode_pair` at this form). -/
theorem sccmpReg_decode_pair (hstep : CcmpReg.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set CcmpReg.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : CcmpReg.Fields)
    (hsinvU : ∀ t s, sinv s →
      sinv { s with regs := update (.compareReg true) t (CcmpReg.operands x) s.regs })
    (hsinvS : ∀ t s, sinv s → sinv { s with regs := recordSample t s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady CcmpReg.form s) (hu' : UserReady CcmpReg.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (condFp (.compareReg true) (CcmpReg.operands x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (CcmpReg.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (CcmpReg.data.encode x)) s s' :=
  scond_decode_pair CcmpReg.data (.compareReg true) CcmpReg.operands
    rfl rfl hstep hf hocc hsinvSee real x
    hsinvU hsinvS pc hu hu' hs

/-- `CCMNREG`: the decoder-level taint rule (`scond_decode_pair` at this form). -/
theorem sccmnReg_decode_pair (hstep : CcmnReg.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set CcmnReg.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : CcmnReg.Fields)
    (hsinvU : ∀ t s, sinv s →
      sinv { s with regs := update (.compareReg false) t (CcmnReg.operands x) s.regs })
    (hsinvS : ∀ t s, sinv s → sinv { s with regs := recordSample t s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady CcmnReg.form s) (hu' : UserReady CcmnReg.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (condFp (.compareReg false) (CcmnReg.operands x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (CcmnReg.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (CcmnReg.data.encode x)) s s' :=
  scond_decode_pair CcmnReg.data (.compareReg false) CcmnReg.operands
    rfl rfl hstep hf hocc hsinvSee real x
    hsinvU hsinvS pc hu hu' hs

/-- `CCMPIMM`: the decoder-level taint rule (`scond_decode_pair` at this form). -/
theorem sccmpImm_decode_pair (hstep : CcmpImm.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set CcmpImm.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : CcmpImm.Fields)
    (hsinvU : ∀ t s, sinv s →
      sinv { s with regs := update (.compareImm true) t (CcmpImm.operands x) s.regs })
    (hsinvS : ∀ t s, sinv s → sinv { s with regs := recordSample t s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady CcmpImm.form s) (hu' : UserReady CcmpImm.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (condFp (.compareImm true) (CcmpImm.operands x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (CcmpImm.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (CcmpImm.data.encode x)) s s' :=
  scond_decode_pair CcmpImm.data (.compareImm true) CcmpImm.operands
    rfl rfl hstep hf hocc hsinvSee real x
    hsinvU hsinvS pc hu hu' hs

/-- `CCMNIMM`: the decoder-level taint rule (`scond_decode_pair` at this form). -/
theorem sccmnImm_decode_pair (hstep : CcmnImm.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set CcmnImm.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : CcmnImm.Fields)
    (hsinvU : ∀ t s, sinv s →
      sinv { s with regs := update (.compareImm false) t (CcmnImm.operands x) s.regs })
    (hsinvS : ∀ t s, sinv s → sinv { s with regs := recordSample t s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady CcmnImm.form s) (hu' : UserReady CcmnImm.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (condFp (.compareImm false) (CcmnImm.operands x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (CcmnImm.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (CcmnImm.data.encode x)) s s' :=
  scond_decode_pair CcmnImm.data (.compareImm false) CcmnImm.operands
    rfl rfl hstep hf hocc hsinvSee real x
    hsinvU hsinvS pc hu hu' hs

end condForms

/-! ## AddSubCarry (`ADC`, `ADCS`, `SBC`, `SBCS`)

The carry flag is read and may be secret; the result (`Rd`, and `NZCV` for the flag-setting forms)
leaves the public set. -/

omit A in
theorem carry_fp_misses_bti (flags : Bool) (x : Forms.AddSubCarry.Operands) :
    ∀ w ∈ Forms.AddSubCarry.footprint flags x, ∀ l ∈ BtiStep.btiReads,
      w.overlaps l = false := by
  intro w hw l hl
  simp only [BtiStep.btiReads, List.mem_cons, List.not_mem_nil, or_false] at hl
  unfold Forms.AddSubCarry.footprint at hw
  cases flags <;> by_cases hd : x.Rd.toNat < 31 <;>
    simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
      List.nil_append, List.cons_append, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw <;>
    (try rcases hw with rfl | rfl) <;> (try subst hw) <;>
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The taint rule for a carry form: from `S` to `S` minus the written footprint. -/
theorem spair_addSubCarry (flags sub : Bool) (x : Forms.AddSubCarry.Operands) {S : SLab}
    (hocc : SInvOccIndep S.sinv)
    (hinvR : ∀ r, S.lab.inv r → S.lab.inv (Forms.AddSubCarry.writeResult flags sub x r))
    (hsinvR : ∀ s, S.sinv s →
      S.sinv { s with regs := Forms.AddSubCarry.writeResult flags sub x s.regs }) :
    SProgPair er S S (S.drop (Forms.AddSubCarry.footprint flags x))
      (Forms.AddSubCarry.execProg flags sub x) (Forms.AddSubCarry.execProg flags sub x) := by
  unfold Forms.AddSubCarry.execProg
  exact spair_bumps hocc _ (spair_setRegs_taint (Forms.AddSubCarry.resultFrames flags sub x)
    hinvR hsinvR)

/-- The decoder-level rule for a carry form, over its `FormData`. -/
theorem scarry_decode_pair {form : Form} (d : FormData form) (flags sub : Bool)
    (opnds : d.Fields → Forms.AddSubCarry.Operands)
    (hcases : d.cases =
      BtiStep.cases (Forms.AddSubCarry.execSpec flags sub opnds) form.seeIndex [])
    (hl : d.lawful = false) (hstep : d.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : d.Fields)
    (hsinvR : ∀ s, sinv s →
      sinv { s with regs := Forms.AddSubCarry.writeResult flags sub (opnds x) s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady form s) (hu' : UserReady form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Forms.AddSubCarry.footprint flags (opnds x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  refine sdecode_pair d hl hstep
    (fun s hu => by rw [hcases]; exact BtiStep.covers form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c (by rw [hcases] at hc'; exact hc') s s'
      hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  rw [hcases] at hcm
  exact spair_btiCases (S := ⟨aluLab pub pubMem, sinv⟩) (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Forms.AddSubCarry.footprint flags (opnds x)))
    (Forms.AddSubCarry.execSpec flags sub opnds) _ [] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
    hsinvSee (fun _ h => h) x
    (spair_addSubCarry flags sub (opnds x) (S := ⟨aluLab pub pubMem, sinv⟩) hocc
      (fun _ h => noBti_frames (Forms.AddSubCarry.resultFrames flags sub _)
        (carry_fp_misses_bti flags _) h) hsinvR) c hcm real

section carryForms
open Forms.AddSubCarry

/-- `ADC`: the decoder-level taint rule (`scarry_decode_pair` at this form). -/
theorem sadc_decode_pair (hstep : Adc.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set Adc.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Adc.Fields)
    (hsinvR : ∀ s, sinv s →
      sinv { s with regs := writeResult false false (Adc.operands x) s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Adc.form s) (hu' : UserReady Adc.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (footprint false (Adc.operands x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Adc.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Adc.data.encode x)) s s' :=
  scarry_decode_pair Adc.data false false Adc.operands rfl rfl hstep hf hocc hsinvSee real x
    hsinvR pc hu hu' hs

/-- `ADCS`: the decoder-level taint rule (`scarry_decode_pair` at this form). -/
theorem sadcs_decode_pair (hstep : Adcs.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set Adcs.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Adcs.Fields)
    (hsinvR : ∀ s, sinv s →
      sinv { s with regs := writeResult true false (Adcs.operands x) s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Adcs.form s) (hu' : UserReady Adcs.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (footprint true (Adcs.operands x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Adcs.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Adcs.data.encode x)) s s' :=
  scarry_decode_pair Adcs.data true false Adcs.operands rfl rfl hstep hf hocc hsinvSee real x
    hsinvR pc hu hu' hs

/-- `SBC`: the decoder-level taint rule (`scarry_decode_pair` at this form). -/
theorem ssbc_decode_pair (hstep : Sbc.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set Sbc.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Sbc.Fields)
    (hsinvR : ∀ s, sinv s →
      sinv { s with regs := writeResult false true (Sbc.operands x) s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Sbc.form s) (hu' : UserReady Sbc.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (footprint false (Sbc.operands x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Sbc.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Sbc.data.encode x)) s s' :=
  scarry_decode_pair Sbc.data false true Sbc.operands rfl rfl hstep hf hocc hsinvSee real x
    hsinvR pc hu hu' hs

/-- `SBCS`: the decoder-level taint rule (`scarry_decode_pair` at this form). -/
theorem ssbcs_decode_pair (hstep : Sbcs.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set Sbcs.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Sbcs.Fields)
    (hsinvR : ∀ s, sinv s →
      sinv { s with regs := writeResult true true (Sbcs.operands x) s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Sbcs.form s) (hu' : UserReady Sbcs.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (footprint true (Sbcs.operands x)))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Sbcs.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Sbcs.data.encode x)) s s' :=
  scarry_decode_pair Sbcs.data true true Sbcs.operands rfl rfl hstep hf hocc hsinvSee real x
    hsinvR pc hu hu' hs

end carryForms

end IsaWitness.Forms.TwoRun
