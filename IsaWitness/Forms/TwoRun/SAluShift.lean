/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SLoad
public import IsaWitness.Forms.TwoRun.BranchProfile
public import IsaWitness.Forms.AddSubShift.Table0
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Bitfield.Table0

/-!
# `Forms.TwoRun.SAluShift`: state-invariant taint rules for shifted ALU/shift & `RET` (D1712)

Provides state-invariant (`SLab` / `SPairAt`) taint-propagating two-run rules for the 7 register
ALU/shift forms used in `Secp256k1.Words.lessThanBit` (`ADD`, `SUB`, `AND`, `BIC`, `ORN`, `ORR`
shifted-register, and `UBFM`/`LSR`) plus the `SLab` lift of `RET` (`sret_decode_pair`).

Because secret operands are allowed (only `Rd` leaves the output public set `S.drop (xFp Rd)`),
these rules compose with `Release.TwoRun.LoadTableInv` and `TwoRunLoadDischarged` for constant-time
straight-line functions operating on secret limbs.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface LdstKit Regime BtiStep
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

variable [A : Facts] {er : Event → Event}

/-! ## Generic `SLab` helpers for taint-propagating `setRegs` and `GuardedBtiStep` -/

omit A in
theorem spair_raise_const {S Se S' : SLab} {e : exception} (h : S.Le Se) :
    SProgPair er S Se S' (.raise (fun _ => e)) (.raise (fun _ => e)) := by
  intro s s' hs
  exact ⟨rfl, SameObs.nil rfl rfl, h s s' hs⟩

theorem spair_setRegs_taint {S Se : SLab} {g : Regs → Regs} {fp : Footprint}
    (hfr : fp.Frames g)
    (hinv : ∀ r, S.lab.inv r → S.lab.inv (g r))
    (hsinv : ∀ s : State, S.sinv s → S.sinv { s with regs := g s.regs }) :
    SProgPair er S Se (S.drop fp) (.setRegs (fun _ => g) fp .done)
      (.setRegs (fun _ => g) fp .done) :=
  spair_setRegs (M := S.drop fp)
    (slow_setRegs (fun _ => hfr) (fun _ => hfr) (fun _ hl => mem_drop hl) (fun _ h => h)
      (fun _ h => hinv _ h) (fun _ h => hinv _ h) hsinv hsinv)
    (spair_done (SLab.Le.refl _))

omit A in
theorem guardedBtiCases_ctx {F : Type} (E : BtiStep.ExecSpec F) (reject : F → Bool)
    (see : Int) (ks : List Nat) {pub : List Loc} (hf : Loc.field .FeatureImpl ∈ pub) :
    ∀ c ∈ GuardedBtiStep.cases E reject see ks, ∀ (L : Lab), L.pub = pub →
      ∀ s s' : State, Low L s s' → c.ctx.Holds s.regs → c.ctx.Holds s'.regs := by
  intro c hc L hL s s' hs hh a ha
  simp only [GuardedBtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;>
  · simp only [GuardedBtiStep.formCase, List.mem_singleton] at ha
    subst ha
    have h0 := hh _ (List.mem_singleton_self _)
    have hfe : s.regs.FeatureImpl = s'.regs.FeatureImpl := by
      have hag := hs.regs _ (hL ▸ hf)
      simpa [Loc.copy] using congrArg (fun r : Regs => r.FeatureImpl) hag
    simpa only [Atom.holds, featureAt, hfe] using h0

theorem spair_guardedBtiCases {F : Type} (E : BtiStep.ExecSpec F) (reject : F → Bool)
    (see : Int) (ks : List Nat) {S Se S' : SLab} (hocc : SInvOccIndep S.sinv)
    (hse : S.Le Se)
    (hsee : ∀ l ∈ S.lab.pub, l ∈ BtiStep.seeFootprint ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ BtiStep.seeFootprint, w.overlaps l = false))
    (hinv : ∀ r, S.lab.inv r → S.lab.inv (Register.SEE.set see r))
    (hsinv : ∀ s : State, S.sinv s → S.sinv { s with regs := Register.SEE.set see s.regs })
    (hbti : ∀ r, S.lab.inv r → NoBti r) (x : F)
    (hE : SProgPair er S Se S' (E.prog x) (E.prog x)) :
    ∀ c ∈ GuardedBtiStep.cases E reject see ks, ∀ (real : Type) [SailReal real],
      SProgPair er S Se S' (c.prog real x) (c.prog real x) := by
  intro c hc real _
  simp only [GuardedBtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine spair_decodePrefix hocc hsee hinv hsinv ?_
    change SProgPair er S Se S'
      (if reject x = true then GuardedBtiStep.undef else GuardedBtiStep.afterDecode E false x)
      (if reject x = true then GuardedBtiStep.undef else GuardedBtiStep.afterDecode E false x)
    split
    · exact spair_raise_const hse
    · exact hE
  · refine spair_decodePrefix hocc hsee hinv hsinv ?_
    change SProgPair er S Se S'
      (if reject x = true then GuardedBtiStep.undef else GuardedBtiStep.afterDecode E true x)
      (if reject x = true then GuardedBtiStep.undef else GuardedBtiStep.afterDecode E true x)
    split
    · exact spair_raise_const hse
    · exact spair_test_false (fun s h _ => hbti _ h s rfl) (fun s h _ => hbti _ h s rfl) hE

/-! ## AddSubShift (`ADD`, `SUB` shifted-register) -/

omit A in
private theorem addSubShift_fp_eq (x : Forms.AddSubShift.Fields) :
    Forms.AddSubShift.resultFootprint false x = xFp x.Rd := by
  simp only [Forms.AddSubShift.resultFootprint, xFp, Bool.false_eq_true, ↓reduceIte,
    List.nil_append]

omit A in
private theorem addSubShift_writeResult_eq (op : Bool) (x : Forms.AddSubShift.Fields) (r : Regs) :
    Forms.AddSubShift.writeResult false op x r =
      Forms.AddSubShift.writeX64 x.Rd (Forms.AddSubShift.result false op x r).1 r := by
  simp only [Forms.AddSubShift.writeResult, Bool.false_eq_true, ↓reduceIte]

private theorem spair_addSubShift_noFlags (op : Bool) (x : Forms.AddSubShift.Fields)
    {S : SLab} (hocc : SInvOccIndep S.sinv)
    (hinvX : ∀ v r, S.lab.inv r → S.lab.inv (Forms.AddSubShift.writeX64 x.Rd v r))
    (hsinvX : ∀ v s, S.sinv s →
      S.sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs }) :
    SProgPair er S S (S.drop (xFp x.Rd))
      (Forms.AddSubShift.execProg false op x) (Forms.AddSubShift.execProg false op x) := by
  unfold Forms.AddSubShift.execProg
  split
  · exact spair_raise_const (SLab.Le.refl _)
  · refine spair_bump hocc (spair_bump hocc (spair_bump hocc ?_))
    rw [← addSubShift_fp_eq x]
    exact spair_setRegs_taint (Forms.AddSubShift.result_frames false op x)
      (fun r hr => by rw [addSubShift_writeResult_eq]; exact hinvX _ r hr)
      (fun s hs => by
        rw [addSubShift_writeResult_eq]
        exact hsinvX _ s hs)

theorem saddShift_decode_pair (hstep : Forms.AddSubShift.Add.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddSubShift.Add.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddSubShift.Fields)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.AddSubShift.Add.form s)
    (hu' : UserReady Forms.AddSubShift.Add.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddSubShift.Add.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddSubShift.Add.data.encode x)) s s' := by
  have hxb : ∀ w ∈ xFp x.Rd, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  refine sdecode_pair Forms.AddSubShift.Add.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddSubShift.Add.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (S := ⟨aluLab pub pubMem, sinv⟩) (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd))
    (Forms.AddSubShift.execSpec false false) _ [] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
    hsinvSee (fun _ h => h) x
    (spair_addSubShift_noFlags false x (S := ⟨aluLab pub pubMem, sinv⟩) hocc
      (fun v _ h => noBti_frames (x_frames _ v) hxb h) hsinvX) c hcm real

theorem ssubShift_decode_pair (hstep : Forms.AddSubShift.Sub.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddSubShift.Sub.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddSubShift.Fields)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.AddSubShift.Sub.form s)
    (hu' : UserReady Forms.AddSubShift.Sub.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddSubShift.Sub.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddSubShift.Sub.data.encode x)) s s' := by
  have hxb : ∀ w ∈ xFp x.Rd, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  refine sdecode_pair Forms.AddSubShift.Sub.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddSubShift.Sub.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (S := ⟨aluLab pub pubMem, sinv⟩) (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd))
    (Forms.AddSubShift.execSpec false true) _ [] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
    hsinvSee (fun _ h => h) x
    (spair_addSubShift_noFlags true x (S := ⟨aluLab pub pubMem, sinv⟩) hocc
      (fun v _ h => noBti_frames (x_frames _ v) hxb h) hsinvX) c hcm real

/-! ## LogicalShift (`AND`, `BIC`, `ORN`, `ORR` shifted-register) -/

omit A in
private theorem logicalShift_fp_eq (x : Forms.LogicalShift.Operands) :
    Forms.LogicalShift.footprint false x = xFp x.Rd := by
  simp only [Forms.LogicalShift.footprint, xFp, Bool.false_eq_true, ↓reduceIte]
  rfl

omit A in
private theorem logicalShift_writeResult_eq (op : LogicalOp) (inv : Bool)
    (x : Forms.LogicalShift.Operands) (r : Regs) :
    Forms.LogicalShift.writeResult op inv false x r =
      Forms.AddSubShift.writeX64 x.Rd (Forms.LogicalShift.result op inv x r).1 r := by
  simp only [Forms.LogicalShift.writeResult, Bool.false_eq_true, ↓reduceIte]

private theorem spair_logicalShift_noFlags (op : LogicalOp) (inv : Bool)
    (x : Forms.LogicalShift.Operands) {S : SLab} (hocc : SInvOccIndep S.sinv)
    (hinvX : ∀ v r, S.lab.inv r → S.lab.inv (Forms.AddSubShift.writeX64 x.Rd v r))
    (hsinvX : ∀ v s, S.sinv s →
      S.sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs }) :
    SProgPair er S S (S.drop (xFp x.Rd))
      (Forms.LogicalShift.execProg op inv false x)
      (Forms.LogicalShift.execProg op inv false x) := by
  unfold Forms.LogicalShift.execProg
  split
  · exact spair_raise_const (SLab.Le.refl _)
  · refine spair_bumps hocc Forms.LogicalShift.sites ?_
    rw [← logicalShift_fp_eq x]
    exact spair_setRegs_taint (fun r => by
      rw [logicalShift_fp_eq, logicalShift_writeResult_eq]; exact x_frames x.Rd _ r)
      (fun r hr => by rw [logicalShift_writeResult_eq]; exact hinvX _ r hr)
      (fun s hs => by
        rw [logicalShift_writeResult_eq]
        exact hsinvX _ s hs)

private theorem slogicalShift_decode_pair {f : Form} (d : FormData f) (hl : d.lawful = false)
    (hstep : d.Step) (op : LogicalOp) (inv : Bool)
    (operands : d.Fields → Forms.LogicalShift.Operands) (see : Int) (ks : List Nat)
    (hc : d.cases = BtiStep.cases (Forms.LogicalShift.execSpec op inv false operands) see ks)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set see s.regs })
    (real : Type) [SailReal real] (x : d.Fields)
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 (operands x).Rd v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady f s) (hu' : UserReady f s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp (operands x).Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  have hxb : ∀ w ∈ xFp (operands x).Rd, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  refine sdecode_pair d hl hstep (fun s hu => hc ▸ BtiStep.covers f _ see ks s hu)
    (fun c hc' s s' hs' h => (hc ▸ btiCases_ctx _ see ks hf) c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  rw [hc]
  intro c hcm
  exact spair_btiCases (S := ⟨aluLab pub pubMem, sinv⟩) (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp (operands x).Rd))
    (Forms.LogicalShift.execSpec op inv false operands) see ks hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames see) see_misses_bti h)
    hsinvSee (fun _ h => h) x
    (spair_logicalShift_noFlags op inv (operands x) (S := ⟨aluLab pub pubMem, sinv⟩) hocc
      (fun v _ h => noBti_frames (x_frames _ v) hxb h) hsinvX) c hcm real

theorem sandShift_decode_pair (hstep : Forms.LogicalShift.And.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.LogicalShift.And.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.LogicalShift.And.Fields)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.LogicalShift.And.form s)
    (hu' : UserReady Forms.LogicalShift.And.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.LogicalShift.And.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.LogicalShift.And.data.encode x)) s s' :=
  slogicalShift_decode_pair Forms.LogicalShift.And.data rfl hstep .LogicalOp_AND false
    Forms.LogicalShift.And.operands _ _ rfl hf hocc hsinvSee real x hsinvX pc hu hu' hs

theorem sbicShift_decode_pair (hstep : Forms.LogicalShift.Bic.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.LogicalShift.Bic.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.LogicalShift.Bic.Fields)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.LogicalShift.Bic.form s)
    (hu' : UserReady Forms.LogicalShift.Bic.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.LogicalShift.Bic.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.LogicalShift.Bic.data.encode x)) s s' :=
  slogicalShift_decode_pair Forms.LogicalShift.Bic.data rfl hstep .LogicalOp_AND true
    Forms.LogicalShift.Bic.operands _ _ rfl hf hocc hsinvSee real x hsinvX pc hu hu' hs

theorem sornShift_decode_pair (hstep : Forms.LogicalShift.Orn.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.LogicalShift.Orn.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.LogicalShift.Orn.Fields)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.LogicalShift.Orn.form s)
    (hu' : UserReady Forms.LogicalShift.Orn.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.LogicalShift.Orn.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.LogicalShift.Orn.data.encode x)) s s' :=
  slogicalShift_decode_pair Forms.LogicalShift.Orn.data rfl hstep .LogicalOp_ORR true
    Forms.LogicalShift.Orn.operands _ _ rfl hf hocc hsinvSee real x hsinvX pc hu hu' hs

theorem sorrShift_decode_pair (hstep : Forms.LogicalShift.Orr.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.LogicalShift.Orr.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.LogicalShift.Orr.Fields)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.LogicalShift.Orr.form s)
    (hu' : UserReady Forms.LogicalShift.Orr.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.LogicalShift.Orr.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.LogicalShift.Orr.data.encode x)) s s' :=
  slogicalShift_decode_pair Forms.LogicalShift.Orr.data rfl hstep .LogicalOp_ORR false
    Forms.LogicalShift.Orr.operands _ _ rfl hf hocc hsinvSee real x hsinvX pc hu hu' hs

/-! ## Bitfield (`UBFM` / `LSR`) -/

omit A in
private theorem bitfield_fp_eq (x : Forms.MaskImmediate.Fields) :
    Forms.Bitfield.footprint x = xFp x.Rd := rfl

private theorem spair_bitfield (extend inzero : Bool) (x : Forms.MaskImmediate.Fields)
    {S : SLab}
    (hinvX : ∀ v r, S.lab.inv r → S.lab.inv (Forms.AddSubShift.writeX64 x.Rd v r))
    (hsinvX : ∀ v s, S.sinv s →
      S.sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs }) :
    SProgPair er S S (S.drop (xFp x.Rd))
      (Forms.Bitfield.execProg extend inzero x) (Forms.Bitfield.execProg extend inzero x) := by
  unfold Forms.Bitfield.execProg
  split
  · exact spair_raise_const (SLab.Le.refl _)
  · split
    · exact spair_raise_const (SLab.Le.refl _)
    · rw [← bitfield_fp_eq x]
      exact spair_setRegs_taint (Forms.Bitfield.resultFrames extend inzero x _ _)
        (fun r hr => hinvX _ r hr)
        (fun s hs => hsinvX _ s hs)

theorem subfm_decode_pair (hstep : Forms.Bitfield.Ubfm.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.Bitfield.Ubfm.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.MaskImmediate.Fields)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.Bitfield.Ubfm.form s)
    (hu' : UserReady Forms.Bitfield.Ubfm.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.Bitfield.Ubfm.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.Bitfield.Ubfm.data.encode x)) s s' := by
  have hxb : ∀ w ∈ xFp x.Rd, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  refine sdecode_pair Forms.Bitfield.Ubfm.data rfl hstep
    (fun s _ => GuardedBtiStep.covers Forms.Bitfield.Ubfm.form _ _ _ s)
    (fun c hc' s s' hs' h => guardedBtiCases_ctx _ _ _ _ hf c hc' _ rfl s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_guardedBtiCases (S := ⟨aluLab pub pubMem, sinv⟩) (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd))
    (Forms.Bitfield.execSpec false true)
    Forms.Bitfield.rejectsBeforeBti Forms.Bitfield.Ubfm.form.seeIndex
    [3985, 3986, 3987, 3988] hocc (SLab.Le.refl _)
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
    hsinvSee (fun _ h => h) x
    (spair_bitfield false true x (S := ⟨aluLab pub pubMem, sinv⟩)
      (fun v _ h => noBti_frames (x_frames _ v) hxb h) hsinvX) c hcm real

/-! ## `RET` `SLab` lift -/

/-- State-invariant lift of `Forms.Branch.RET` (`quietPForm_decode_pair`) to any `SLab` whose
`sinv` is preserved across `RET` outcomes. -/
theorem sret_decode_pair (hstep : Forms.Branch.RET.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Forms.Branch.RET.data.reads, l ∈ pub)
    (hprof : ProfilePair er ⟨pub, pubMem, ProfInv⟩)
    (real : Type) [SailReal real] (x : Forms.Branch.RET.data.Fields) (pc : Int)
    (hok : ∀ s t, UserReady Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → sinv t)
    {s s' : State} (hu : UserReady Forms.Branch.RET.form s)
    (hu' : UserReady Forms.Branch.RET.form s')
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := ProfInv }, sinv⟩ s s') :
    SPairAt er ⟨{ pub := pub, pubMem := pubMem, inv := ProfInv }, sinv⟩
      ⟨{ pub := pub, pubMem := pubMem, inv := ProfInv }, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.Branch.RET.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.Branch.RET.data.encode x)) s s' :=
  have hw : ∀ w ∈ Forms.Branch.RET.data.writes, isVlow w = false := by decide
  have hwb : ∀ w ∈ Forms.Branch.RET.data.writes,
      w.overlaps (.pstate .BTYPE) = false ∧ w.overlaps (.field .FeatureImpl) = false := by decide
  SPairAt.ofPairAt
    (quietPForm_decode_pair Forms.Branch.RET.form Forms.Branch.RET.data rfl rfl hstep
      hR (closed_of_noVlow hvl hw)
      (fun _ _ fr hsub _ h => profInv_frames fr (fun w hm => (hwb w (hsub w hm)).1)
        (fun w hm => (hwb w (hsub w hm)).2) h)
      hprof (quietP_btiCases (fun _ h => h) _ _ _ (quietP_RET (fun _ h => h)))
      (btiCases_ctx _ _ _ hf) real x pc hu hu' hs.1)
    (fun _ t h => hok s t hu hs.2.1 h)
    (fun _ t' h => hok s' t' hu' hs.2.2 h)
    (fun e t h => herr s e t hu hs.2.1 h)
    (fun e' t' h => herr s' e' t' hu' hs.2.2 h)

end IsaWitness.Forms.TwoRun
