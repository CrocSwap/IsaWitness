/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SAluShift
public import IsaWitness.Forms.Extract.Table0

/-! State-invariant decoder pairs for integer results with possibly private operands. -/
public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Loc Form FormData State UserReady Prog)
open IsaWitness.ModelIface LdstKit Regime BtiStep
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false
variable [A : Facts] {er : Event → Event}

/-- A fixed instruction can reject both inputs or write an arbitrary function
of the registers. Only the written GPR footprint leaves the public set. -/
theorem sgprResult_decode_pair {f : Form} (d : FormData f) (hl : d.lawful = false)
    (hstep : d.Step) (E : BtiStep.ExecSpec d.Fields)
    (hc : d.cases = BtiStep.cases E f.seeIndex [])
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set f.seeIndex s.regs })
    (real : Type) [SailReal real] (x : d.Fields) (dst : BitVec 5)
    (hexec : E.prog x = Prog.raise (fun _ => exception.Error_Undefined ()) ∨
      ∃ ks v, E.prog x = GprResult.prog ks dst v)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := Forms.AddSubShift.writeX64 dst v s.regs })
    (pc : Int) {s s' : State} (hu : UserReady f s) (hu' : UserReady f s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp dst)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  have hxb : ∀ w ∈ xFp dst, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  refine sdecode_pair d hl hstep (fun s hu => hc ▸ BtiStep.covers f E f.seeIndex [] s hu)
    (fun c hm s t h => (hc ▸ btiCases_ctx E f.seeIndex [] hf) c hm s t h.1)
    real x ?_ pc hu hu' hs
  rw [hc]
  intro c hm
  refine spair_btiCases (er := er) (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp dst)) E f.seeIndex [] hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
    hsinvSee (fun _ h => h) x ?_ c hm real
  rcases hexec with h | ⟨ks, v, h⟩
  · rw [h]
    exact spair_raise_const (SLab.Le.refl _)
  · rw [h]
    refine spair_bumps hocc ks ?_
    exact spair_setRegs_taint (GprResult.frames dst v)
      (fun _ h => noBti_frames (x_frames _ _) hxb h) (fun _ h => hsinvX _ _ h)

/-- EXTR, both widths and all register choices, including the ROR alias.
Mismatched N and out-of-width shifts reach the paired undefined path. -/
theorem sextr_decode_pair (hstep : Forms.Extract.Extr.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.Extract.Extr.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.Extract.Extr.Fields)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.Extract.Extr.form s) (hu' : UserReady Forms.Extract.Extr.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.Extract.Extr.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.Extract.Extr.data.encode x)) s s' := by
  refine sgprResult_decode_pair Forms.Extract.Extr.data rfl hstep
    (Forms.Extract.execSpec Forms.Extract.Extr.operands) rfl
    hf hocc hsinvSee real x x.Rd ?_ hsinvX pc hu hu' hs
  change Forms.Extract.execProg _ = _ ∨ ∃ ks v, Forms.Extract.execProg _ = _
  unfold Forms.Extract.execProg
  split
  · exact .inl rfl
  · exact .inr ⟨[], Forms.Extract.result (Forms.Extract.Extr.operands x), rfl⟩

end IsaWitness.Forms.TwoRun
