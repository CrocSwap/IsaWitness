/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SAluShift
public import IsaWitness.Forms.TwoRun.AddSubImm
public import IsaWitness.Forms.AddSubImm.Table0
public import IsaWitness.Forms.MoveWide.Table0
public import IsaWitness.Forms.AddressRelative.Table0

/-!
# `Forms.TwoRun.SAluImm`: `SLab` rules for `AddSubImm`, `MoveWide`, `AddressRelative` (D1760 B1-WS1)

Theorem-only (zero `def`s per C2/C7). Provides state-invariant (`SLab` / `SPairAt`) two-run rules
for the 9 immediate / PC-relative ALU forms used in `Scalar.isCanonical` and `FE_*`/`Scalar_*`:
* `AddSubImm` (`Add`, `Adds`, `Sub`, `Subs`): taint-dropping (`S.drop (resultFootprint S x)`) and
  public-preserving (`_pub`, when source `Rn`/`SP_EL0` is in `pub`).
* `MoveWide` (`Movz`, `Movk`, `Movn`): taint-dropping (`S.drop (xFp x.Rd)`) and public-preserving
  (`_pub` for constant loads `Movz`/`Movn` and for `Movk` when `Rd ∈ pub`).
* `AddressRelative` (`Adr`, `Adrp`): taint-dropping (`S.drop (xFp x.Rd)`) and public-preserving
  (`_pub`, since `_PC ∈ pub`).
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface LdstKit Regime BtiStep
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

variable [A : Facts] {er : Event → Event}

/-! ## Generic `SLab` helpers for public-preserving `setRegs` -/

theorem spair_setRegs_pub {S Se : SLab} {g : Regs → Regs} {fp : Footprint}
    (hfr : fp.Frames g)
    (hw : ∀ s s', SLow S s s' → Agree fp (g s.regs) (g s'.regs))
    (hpub : ∀ l ∈ S.lab.pub, l ∈ fp ∨ ∀ w ∈ fp, w.overlaps l = false)
    (hinv : ∀ r, S.lab.inv r → S.lab.inv (g r))
    (hsinv : ∀ s : State, S.sinv s → S.sinv { s with regs := g s.regs }) :
    SProgPair er S Se S (.setRegs (fun _ => g) fp .done)
      (.setRegs (fun _ => g) fp .done) :=
  spair_setRegs (M := S)
    (slow_setRegs_pub (fun _ => hfr) (fun _ => hfr) hw
      (fun l hl => (hpub l hl).elim Or.inl (fun hd => Or.inr ⟨hl, hd⟩))
      (fun _ h => h) (fun _ h => hinv _ h) (fun _ h => hinv _ h) hsinv hsinv)
    (spair_done (SLab.Le.refl _))

omit A in
private theorem xFp_pub_split {pub : List Loc} (hvl : ∀ l ∈ pub, isVlow l = false)
    (Rd : BitVec 5) :
    ∀ l ∈ pub, l ∈ xFp Rd ∨ ∀ w ∈ xFp Rd, w.overlaps l = false := by
  intro l hl
  have hvl' := hvl l hl
  unfold xFp
  split
  · rename_i hlt
    by_cases heq : l = Loc.gpr ⟨Rd.toNat, hlt⟩
    · exact Or.inl (by simp [heq])
    · refine Or.inr (fun w hw => ?_)
      simp only [List.mem_singleton] at hw; subst hw
      cases l with
      | gpr j =>
        have hne : (⟨Rd.toNat, hlt⟩ : Fin 31) ≠ j := fun h => heq (congrArg Loc.gpr h.symm)
        simp [Loc.overlaps, hne]
      | vlow _ => cases hvl'
      | _ => rfl
  · exact Or.inr (fun _ hw => by cases hw)

omit A in
private theorem resultFp_pub_split {pub : List Loc} (hvl : ∀ l ∈ pub, isVlow l = false)
    (S : Bool) (x : Forms.AddSubImm.Fields) :
    ∀ l ∈ pub, l ∈ Forms.AddSubImm.resultFootprint S x ∨
      ∀ w ∈ Forms.AddSubImm.resultFootprint S x, w.overlaps l = false := by
  intro l hl
  have hvl' := hvl l hl
  unfold Forms.AddSubImm.resultFootprint Forms.AddSubImm.dstFootprint
  cases S <;> by_cases hlt : x.Rd.toNat < 31 <;> simp only [hlt, ↓reduceDIte, ↓reduceIte,
    Bool.false_eq_true, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false]
  · by_cases heq : l = Loc.gpr ⟨x.Rd.toNat, hlt⟩
    · exact Or.inl heq
    · refine Or.inr (fun w hw => ?_); subst hw
      cases l with
      | gpr j =>
        have hne : (⟨x.Rd.toNat, hlt⟩ : Fin 31) ≠ j := fun h => heq (congrArg Loc.gpr h.symm)
        simp [Loc.overlaps, hne]
      | vlow _ => cases hvl'
      | _ => rfl
  · by_cases heq : l = Loc.field .SP_EL0
    · exact Or.inl heq
    · refine Or.inr (fun w hw => ?_); subst hw
      cases l with
      | field f => cases f <;> first | exact absurd rfl heq | rfl
      | _ => rfl
  · by_cases h1 : l = Loc.nzcv
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : l = Loc.gpr ⟨x.Rd.toNat, hlt⟩
      · exact Or.inl (Or.inr h2)
      · refine Or.inr (fun w hw => ?_)
        rcases hw with rfl | rfl
        · cases l <;> first | exact absurd rfl h1 | rfl
        · cases l with
          | gpr j =>
            have hne : (⟨x.Rd.toNat, hlt⟩ : Fin 31) ≠ j := fun h => h2 (congrArg Loc.gpr h.symm)
            simp [Loc.overlaps, hne]
          | vlow _ => cases hvl'
          | _ => rfl
  · by_cases h1 : l = Loc.nzcv
    · exact Or.inl h1
    · refine Or.inr (fun w hw => ?_); subst hw
      cases l <;> first | exact absurd rfl h1 | rfl

omit A in
private theorem xFp_misses_bti (Rd : BitVec 5) :
    ∀ w ∈ xFp Rd, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
  fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw

/-! ## `AddSubImm`: taint-dropping and public-preserving `SLab` rules -/

private theorem addSubImm_exec_spair (S op : Bool) {pub : List Loc} {pubMem : Nat → Prop}
    {sinv : State → Prop} (hocc : SInvOccIndep sinv) (x : Forms.AddSubImm.Fields)
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubImm.writeResult S op x s.regs }) :
    SProgPair er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Forms.AddSubImm.resultFootprint S x))
      (Forms.AddSubImm.execProg S op x) (Forms.AddSubImm.execProg S op x) :=
  spair_bump hocc <| spair_bump hocc <| spair_bump hocc <|
    spair_setRegs_taint (Forms.AddSubImm.result_frames S op x)
      (fun _ h => noBti_frames (Forms.AddSubImm.result_frames S op x)
        (resultFootprint_misses_bti S x) h) hsinvW

private theorem addSubImm_exec_spair_pub (S op : Bool) {pub : List Loc} {pubMem : Nat → Prop}
    {sinv : State → Prop} (hocc : SInvOccIndep sinv)
    (hvl : ∀ l ∈ pub, isVlow l = false) (x : Forms.AddSubImm.Fields)
    (hRn : (if h : x.Rn.toNat < 31 then Loc.gpr ⟨x.Rn.toNat, h⟩ else Loc.field .SP_EL0) ∈ pub)
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubImm.writeResult S op x s.regs }) :
    SProgPair er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ⟨aluLab pub pubMem, sinv⟩
      (Forms.AddSubImm.execProg S op x) (Forms.AddSubImm.execProg S op x) := by
  refine spair_bump hocc <| spair_bump hocc <| spair_bump hocc <|
    spair_setRegs_pub (Forms.AddSubImm.result_frames S op x) ?_ (resultFp_pub_split hvl S x)
      (fun _ h => noBti_frames (Forms.AddSubImm.result_frames S op x)
        (resultFootprint_misses_bti S x) h) hsinvW
  intro s s' hs
  have hop64 : Forms.AddSubImm.op64 x.Rn s.regs = Forms.AddSubImm.op64 x.Rn s'.regs := by
    unfold Forms.AddSubImm.op64
    by_cases hlt : x.Rn.toNat < 31
    · have hne : x.Rn.toNat ≠ 31 := by omega
      simp only [hlt, ↓reduceDIte] at hRn
      have hag := hs.1.regs _ hRn
      have hget : s.regs.gpr[x.Rn.toNat]'hlt = s'.regs.gpr[x.Rn.toNat]'hlt := by
        simpa [Loc.copy, Vector.getElem_set_self] using
          congrArg (fun r : Regs => r.gpr[x.Rn.toNat]'hlt) hag
      simp [hlt, hget]
    · have heq : x.Rn.toNat = 31 := by have := x.Rn.isLt; omega
      simp only [hlt, ↓reduceDIte] at hRn
      have hag := hs.1.regs _ hRn
      have hget := congrArg (fun r : Regs => r.SP_EL0) hag
      simp only [Loc.copy] at hget
      simp [heq, hget]
  have hres : Forms.AddSubImm.result S op x s.regs = Forms.AddSubImm.result S op x s'.regs := by
    simp only [Forms.AddSubImm.result, Forms.AddSubImm.op32, hop64]
  intro l hl
  unfold Forms.AddSubImm.resultFootprint Forms.AddSubImm.dstFootprint at hl
  unfold Forms.AddSubImm.writeResult Forms.AddSubImm.writeDst
  rw [hres]
  cases S <;> by_cases hd : x.Rd.toNat < 31 <;>
    simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    (try rcases hl with rfl | rfl) <;> (try subst hl) <;>
    simp [Loc.copy, hd, Forms.AddSubImm.setNZCV]

theorem saddImm_decode_pair (hstep : Forms.AddSubImm.Add.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddSubImm.Add.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddSubImm.Fields)
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubImm.writeResult false false x s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.AddSubImm.Add.form s)
    (hu' : UserReady Forms.AddSubImm.Add.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Forms.AddSubImm.resultFootprint false x))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Add.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Add.data.encode x)) s s' := by
  refine sdecode_pair Forms.AddSubImm.Add.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddSubImm.Add.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.AddSubImm.execSpec false false) _ [3924] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (addSubImm_exec_spair false false hocc x hsinvW) c hcm real

theorem saddImm_decode_pair_pub (hstep : Forms.AddSubImm.Add.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddSubImm.Add.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddSubImm.Fields)
    (hRn : (if h : x.Rn.toNat < 31 then Loc.gpr ⟨x.Rn.toNat, h⟩ else Loc.field .SP_EL0) ∈ pub)
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubImm.writeResult false false x s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.AddSubImm.Add.form s)
    (hu' : UserReady Forms.AddSubImm.Add.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Add.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Add.data.encode x)) s s' := by
  refine sdecode_pair Forms.AddSubImm.Add.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddSubImm.Add.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.AddSubImm.execSpec false false) _ [3924] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (addSubImm_exec_spair_pub false false hocc hvl x hRn hsinvW) c hcm real

theorem saddsImm_decode_pair (hstep : Forms.AddSubImm.Adds.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddSubImm.Adds.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddSubImm.Fields)
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubImm.writeResult true false x s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.AddSubImm.Adds.form s)
    (hu' : UserReady Forms.AddSubImm.Adds.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Forms.AddSubImm.resultFootprint true x))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Adds.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Adds.data.encode x)) s s' := by
  refine sdecode_pair Forms.AddSubImm.Adds.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddSubImm.Adds.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.AddSubImm.execSpec true false) _ [3925] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (addSubImm_exec_spair true false hocc x hsinvW) c hcm real

theorem saddsImm_decode_pair_pub (hstep : Forms.AddSubImm.Adds.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddSubImm.Adds.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddSubImm.Fields)
    (hRn : (if h : x.Rn.toNat < 31 then Loc.gpr ⟨x.Rn.toNat, h⟩ else Loc.field .SP_EL0) ∈ pub)
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubImm.writeResult true false x s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.AddSubImm.Adds.form s)
    (hu' : UserReady Forms.AddSubImm.Adds.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Adds.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Adds.data.encode x)) s s' := by
  refine sdecode_pair Forms.AddSubImm.Adds.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddSubImm.Adds.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.AddSubImm.execSpec true false) _ [3925] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (addSubImm_exec_spair_pub true false hocc hvl x hRn hsinvW) c hcm real

theorem ssubImm_decode_pair (hstep : Forms.AddSubImm.Sub.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddSubImm.Sub.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddSubImm.Fields)
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubImm.writeResult false true x s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.AddSubImm.Sub.form s)
    (hu' : UserReady Forms.AddSubImm.Sub.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Forms.AddSubImm.resultFootprint false x))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Sub.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Sub.data.encode x)) s s' := by
  refine sdecode_pair Forms.AddSubImm.Sub.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddSubImm.Sub.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.AddSubImm.execSpec false true) _ [3926] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (addSubImm_exec_spair false true hocc x hsinvW) c hcm real

theorem ssubImm_decode_pair_pub (hstep : Forms.AddSubImm.Sub.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddSubImm.Sub.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddSubImm.Fields)
    (hRn : (if h : x.Rn.toNat < 31 then Loc.gpr ⟨x.Rn.toNat, h⟩ else Loc.field .SP_EL0) ∈ pub)
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubImm.writeResult false true x s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.AddSubImm.Sub.form s)
    (hu' : UserReady Forms.AddSubImm.Sub.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Sub.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Sub.data.encode x)) s s' := by
  refine sdecode_pair Forms.AddSubImm.Sub.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddSubImm.Sub.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.AddSubImm.execSpec false true) _ [3926] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (addSubImm_exec_spair_pub false true hocc hvl x hRn hsinvW) c hcm real

theorem ssubsImm_decode_pair (hstep : Forms.AddSubImm.Subs.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddSubImm.Subs.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddSubImm.Fields)
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubImm.writeResult true true x s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.AddSubImm.Subs.form s)
    (hu' : UserReady Forms.AddSubImm.Subs.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Forms.AddSubImm.resultFootprint true x))
      (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Subs.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Subs.data.encode x)) s s' := by
  refine sdecode_pair Forms.AddSubImm.Subs.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddSubImm.Subs.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.AddSubImm.execSpec true true) _ [3927] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (addSubImm_exec_spair true true hocc x hsinvW) c hcm real

theorem ssubsImm_decode_pair_pub (hstep : Forms.AddSubImm.Subs.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddSubImm.Subs.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddSubImm.Fields)
    (hRn : (if h : x.Rn.toNat < 31 then Loc.gpr ⟨x.Rn.toNat, h⟩ else Loc.field .SP_EL0) ∈ pub)
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubImm.writeResult true true x s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.AddSubImm.Subs.form s)
    (hu' : UserReady Forms.AddSubImm.Subs.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Subs.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddSubImm.Subs.data.encode x)) s s' := by
  refine sdecode_pair Forms.AddSubImm.Subs.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddSubImm.Subs.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.AddSubImm.execSpec true true) _ [3927] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (addSubImm_exec_spair_pub true true hocc hvl x hRn hsinvW) c hcm real

/-! ## `MoveWide` (`Movz`, `Movk`, `Movn`): taint-dropping & public-preserving `SLab` rules -/

private theorem moveWide_exec_spair (op : MoveWideOp) {pub : List Loc} {pubMem : Nat → Prop}
    {sinv : State → Prop} (hocc : SInvOccIndep sinv) (x : Forms.MoveWide.Fields)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs }) :
    SProgPair er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd))
      (Forms.MoveWide.execProg op x) (Forms.MoveWide.execProg op x) := by
  unfold Forms.MoveWide.execProg
  split
  · exact spair_raise_const (SLab.Le.refl _)
  · exact spair_bump hocc <| spair_setRegs_taint (fp := xFp x.Rd)
      (Forms.MoveWide.write_frames op x)
      (fun _ h => noBti_frames (Forms.MoveWide.write_frames op x) (xFp_misses_bti x.Rd) h)
      (fun s hs => hsinvX _ s hs)

private theorem moveWide_exec_spair_pub (op : MoveWideOp) {pub : List Loc} {pubMem : Nat → Prop}
    {sinv : State → Prop} (hocc : SInvOccIndep sinv)
    (hvl : ∀ l ∈ pub, isVlow l = false) (x : Forms.MoveWide.Fields)
    (hRd : op = .MoveWideOp_K → ∀ h : x.Rd.toNat < 31, Loc.gpr ⟨x.Rd.toNat, h⟩ ∈ pub)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs }) :
    SProgPair er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ⟨aluLab pub pubMem, sinv⟩
      (Forms.MoveWide.execProg op x) (Forms.MoveWide.execProg op x) := by
  unfold Forms.MoveWide.execProg
  split
  · exact spair_raise_const (SLab.Le.refl _)
  · refine spair_bump hocc <| spair_setRegs_pub (fp := xFp x.Rd)
      (Forms.MoveWide.write_frames op x) ?_ (xFp_pub_split hvl x.Rd)
      (fun _ h => noBti_frames (Forms.MoveWide.write_frames op x) (xFp_misses_bti x.Rd) h)
      (fun s hs => hsinvX _ s hs)
    intro s s' hs
    have hres : Forms.MoveWide.result op x s.regs = Forms.MoveWide.result op x s'.regs := by
      cases op with
      | MoveWideOp_Z =>
        have h1 : (MoveWideOp.MoveWideOp_Z == MoveWideOp.MoveWideOp_K) = false := by decide
        simp [Forms.MoveWide.result, Forms.MoveWide.moveResult, h1]
      | MoveWideOp_N =>
        have h1 : (MoveWideOp.MoveWideOp_N == MoveWideOp.MoveWideOp_K) = false := by decide
        simp [Forms.MoveWide.result, Forms.MoveWide.moveResult, h1]
      | MoveWideOp_K =>
        have hrd : Forms.AddSubShift.rd64 x.Rd s.regs = Forms.AddSubShift.rd64 x.Rd s'.regs :=
          rd64_low (hRd rfl) s s' hs.1
        have hrd32 : Forms.AddSubShift.rd32 x.Rd s.regs = Forms.AddSubShift.rd32 x.Rd s'.regs := by
          unfold Forms.AddSubShift.rd32
          by_cases hlt : x.Rd.toNat < 31
          · have hne : x.Rd.toNat ≠ 31 := by omega
            have hag := hs.1.regs _ (hRd rfl hlt)
            have hg : s.regs.gpr[x.Rd.toNat]'hlt = s'.regs.gpr[x.Rd.toNat]'hlt := by
              simpa [Loc.copy, Vector.getElem_set_self] using
                congrArg (fun r : Regs => r.gpr[x.Rd.toNat]'hlt) hag
            simp [hne, hlt, hg]
          · have heq : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
            simp [heq]
        simp only [Forms.MoveWide.result, hrd, hrd32]
    intro l hl
    unfold xFp at hl
    split at hl
    · rename_i hlt
      have hne : x.Rd.toNat ≠ 31 := by omega
      simp only [List.mem_singleton] at hl; subst hl
      simp [Forms.MoveWide.writeResult, Forms.AddSubShift.writeX64, hne, hres, Loc.copy,
        Forms.AddSubShift.set_after]
    · cases hl

theorem smovz_decode_pair (hstep : Forms.MoveWide.Movz.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.MoveWide.Movz.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.MoveWide.Fields)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.MoveWide.Movz.form s)
    (hu' : UserReady Forms.MoveWide.Movz.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.MoveWide.Movz.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.MoveWide.Movz.data.encode x)) s s' := by
  refine sdecode_pair Forms.MoveWide.Movz.data rfl hstep
    (fun s hu => BtiStep.covers Forms.MoveWide.Movz.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.MoveWide.execSpec .MoveWideOp_Z) _ [4661] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (moveWide_exec_spair .MoveWideOp_Z hocc x hsinvX) c hcm real

theorem smovz_decode_pair_pub (hstep : Forms.MoveWide.Movz.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.MoveWide.Movz.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.MoveWide.Fields)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.MoveWide.Movz.form s)
    (hu' : UserReady Forms.MoveWide.Movz.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.MoveWide.Movz.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.MoveWide.Movz.data.encode x)) s s' := by
  refine sdecode_pair Forms.MoveWide.Movz.data rfl hstep
    (fun s hu => BtiStep.covers Forms.MoveWide.Movz.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.MoveWide.execSpec .MoveWideOp_Z) _ [4661] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (moveWide_exec_spair_pub .MoveWideOp_Z hocc hvl x (fun h => by cases h) hsinvX) c hcm real

theorem smovk_decode_pair (hstep : Forms.MoveWide.Movk.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.MoveWide.Movk.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.MoveWide.Fields)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.MoveWide.Movk.form s)
    (hu' : UserReady Forms.MoveWide.Movk.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.MoveWide.Movk.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.MoveWide.Movk.data.encode x)) s s' := by
  refine sdecode_pair Forms.MoveWide.Movk.data rfl hstep
    (fun s hu => BtiStep.covers Forms.MoveWide.Movk.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.MoveWide.execSpec .MoveWideOp_K) _ [4659] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (moveWide_exec_spair .MoveWideOp_K hocc x hsinvX) c hcm real

theorem smovk_decode_pair_pub (hstep : Forms.MoveWide.Movk.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.MoveWide.Movk.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.MoveWide.Fields)
    (hRd : ∀ h : x.Rd.toNat < 31, Loc.gpr ⟨x.Rd.toNat, h⟩ ∈ pub)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.MoveWide.Movk.form s)
    (hu' : UserReady Forms.MoveWide.Movk.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.MoveWide.Movk.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.MoveWide.Movk.data.encode x)) s s' := by
  refine sdecode_pair Forms.MoveWide.Movk.data rfl hstep
    (fun s hu => BtiStep.covers Forms.MoveWide.Movk.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.MoveWide.execSpec .MoveWideOp_K) _ [4659] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (moveWide_exec_spair_pub .MoveWideOp_K hocc hvl x (fun _ => hRd) hsinvX) c hcm real

theorem smovn_decode_pair (hstep : Forms.MoveWide.Movn.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.MoveWide.Movn.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.MoveWide.Fields)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.MoveWide.Movn.form s)
    (hu' : UserReady Forms.MoveWide.Movn.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.MoveWide.Movn.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.MoveWide.Movn.data.encode x)) s s' := by
  refine sdecode_pair Forms.MoveWide.Movn.data rfl hstep
    (fun s hu => BtiStep.covers Forms.MoveWide.Movn.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.MoveWide.execSpec .MoveWideOp_N) _ [4660] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (moveWide_exec_spair .MoveWideOp_N hocc x hsinvX) c hcm real

theorem smovn_decode_pair_pub (hstep : Forms.MoveWide.Movn.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.MoveWide.Movn.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.MoveWide.Fields)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.MoveWide.Movn.form s)
    (hu' : UserReady Forms.MoveWide.Movn.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.MoveWide.Movn.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.MoveWide.Movn.data.encode x)) s s' := by
  refine sdecode_pair Forms.MoveWide.Movn.data rfl hstep
    (fun s hu => BtiStep.covers Forms.MoveWide.Movn.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.MoveWide.execSpec .MoveWideOp_N) _ [4660] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (moveWide_exec_spair_pub .MoveWideOp_N hocc hvl x (fun h => by cases h) hsinvX) c hcm real

/-! ## `AddressRelative` (`Adr`, `Adrp`): taint-dropping & public-preserving `SLab` rules -/

private theorem addrRel_exec_spair {F : Type} (page : Bool)
    (operands : F → Forms.AddressRelative.Operands) {pub : List Loc} {pubMem : Nat → Prop}
    {sinv : State → Prop} (x : F)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 (operands x).Rd v s.regs }) :
    SProgPair er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp (operands x).Rd))
      ((Forms.AddressRelative.execSpec page operands).prog x)
      ((Forms.AddressRelative.execSpec page operands).prog x) :=
  spair_setRegs_taint (fp := xFp (operands x).Rd)
    (GprResult.frames (operands x).Rd _)
    (fun _ h => noBti_frames (GprResult.frames (operands x).Rd _)
      (xFp_misses_bti (operands x).Rd) h)
    (fun s hs => hsinvX _ s hs)

private theorem addrRel_exec_spair_pub {F : Type} (page : Bool)
    (operands : F → Forms.AddressRelative.Operands) {pub : List Loc} {pubMem : Nat → Prop}
    {sinv : State → Prop} (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (x : F)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 (operands x).Rd v s.regs }) :
    SProgPair er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ⟨aluLab pub pubMem, sinv⟩
      ((Forms.AddressRelative.execSpec page operands).prog x)
      ((Forms.AddressRelative.execSpec page operands).prog x) := by
  refine spair_setRegs_pub (fp := xFp (operands x).Rd)
    (GprResult.frames (operands x).Rd _) ?_ (xFp_pub_split hvl (operands x).Rd)
    (fun _ h => noBti_frames (GprResult.frames (operands x).Rd _)
      (xFp_misses_bti (operands x).Rd) h)
    (fun s hs => hsinvX _ s hs)
  intro s s' hs
  have hpcEq : s.regs._PC = s'.regs._PC := by
    have hag := hs.1.regs _ hpc
    simpa [Loc.copy] using congrArg (fun r : Regs => r._PC) hag
  have hval : Forms.AddressRelative.value page (operands x) s.regs =
      Forms.AddressRelative.value page (operands x) s'.regs := by
    simp only [Forms.AddressRelative.value, hpcEq]
  intro l hl
  unfold xFp at hl
  split at hl
  · rename_i hlt
    have hne : (operands x).Rd.toNat ≠ 31 := by omega
    simp only [List.mem_singleton] at hl; subst hl
    simp [Forms.AddSubShift.writeX64, hne, hval, Loc.copy,
      Forms.AddSubShift.set_after]
  · cases hl

theorem sadr_decode_pair (hstep : Forms.AddressRelative.Adr.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddressRelative.Adr.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddressRelative.Adr.Fields)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.AddressRelative.Adr.form s)
    (hu' : UserReady Forms.AddressRelative.Adr.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddressRelative.Adr.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddressRelative.Adr.data.encode x)) s s' := by
  refine sdecode_pair Forms.AddressRelative.Adr.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddressRelative.Adr.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.AddressRelative.execSpec false Forms.AddressRelative.Adr.operands)
    _ [3940] hocc (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (addrRel_exec_spair false Forms.AddressRelative.Adr.operands x hsinvX) c hcm real

theorem sadr_decode_pair_pub (hstep : Forms.AddressRelative.Adr.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hocc : SInvOccIndep sinv) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddressRelative.Adr.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddressRelative.Adr.Fields)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.AddressRelative.Adr.form s)
    (hu' : UserReady Forms.AddressRelative.Adr.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddressRelative.Adr.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddressRelative.Adr.data.encode x)) s s' := by
  refine sdecode_pair Forms.AddressRelative.Adr.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddressRelative.Adr.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.AddressRelative.execSpec false Forms.AddressRelative.Adr.operands)
    _ [3940] hocc (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (addrRel_exec_spair_pub false Forms.AddressRelative.Adr.operands hpc hvl x hsinvX) c hcm real

theorem sadrp_decode_pair (hstep : Forms.AddressRelative.Adrp.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddressRelative.Adrp.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddressRelative.Adrp.Fields)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.AddressRelative.Adrp.form s)
    (hu' : UserReady Forms.AddressRelative.Adrp.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddressRelative.Adrp.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddressRelative.Adrp.data.encode x)) s s' := by
  refine sdecode_pair Forms.AddressRelative.Adrp.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddressRelative.Adrp.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.AddressRelative.execSpec true Forms.AddressRelative.Adrp.operands)
    _ [3941] hocc (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (addrRel_exec_spair true Forms.AddressRelative.Adrp.operands x hsinvX) c hcm real

theorem sadrp_decode_pair_pub (hstep : Forms.AddressRelative.Adrp.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hocc : SInvOccIndep sinv) (hvl : ∀ l ∈ pub, isVlow l = false)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddressRelative.Adrp.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddressRelative.Adrp.Fields)
    (hsinvX : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady Forms.AddressRelative.Adrp.form s)
    (hu' : UserReady Forms.AddressRelative.Adrp.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddressRelative.Adrp.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddressRelative.Adrp.data.encode x)) s s' := by
  refine sdecode_pair Forms.AddressRelative.Adrp.data rfl hstep
    (fun s hu => BtiStep.covers Forms.AddressRelative.Adrp.form _ _ _ s hu)
    (fun c hc' s s' hs' h => btiCases_ctx _ _ _ hf c hc' s s' hs'.1 h)
    real x ?_ pc hu hu' hs
  intro c hcm
  exact spair_btiCases (Forms.AddressRelative.execSpec true Forms.AddressRelative.Adrp.operands)
    _ [3941] hocc (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (see_frames _) see_misses_bti h) hsinvSee (fun _ h => h) x
    (addrRel_exec_spair_pub true Forms.AddressRelative.Adrp.operands hpc hvl x hsinvX) c hcm real

end IsaWitness.Forms.TwoRun
