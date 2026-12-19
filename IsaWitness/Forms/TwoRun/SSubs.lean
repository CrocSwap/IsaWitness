/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SRegisterResult
public import IsaWitness.Forms.AddSubExtend.Table0

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Loc Form FormData State UserReady Prog)
open IsaWitness.ModelIface LdstKit Regime BtiStep
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false
variable [A : Facts] {er : Event → Event}


omit A in
private theorem flagsMiss (d : BitVec 5) :
    ∀ w ∈ Loc.nzcv :: xFp d, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false := by
  intro w hw l hl
  rcases List.mem_cons.mp hw with rfl | hw
  · revert l
    decide
  · exact xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw

/-- SUBS (shifted register), including CMP. Taint NZCV and any written general register. -/
theorem ssubsShift_decode_pair (hstep : Forms.AddSubShift.Subs.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddSubShift.Subs.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddSubShift.Fields)
    (hw : ∀ s, sinv s → sinv { s with regs := Forms.AddSubShift.writeResult true true x s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.AddSubShift.Subs.form s) (hu' : UserReady Forms.AddSubShift.Subs.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Loc.nzcv :: xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddSubShift.Subs.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddSubShift.Subs.data.encode x)) s s' := by
  refine sregisterResult_decode_pair Forms.AddSubShift.Subs.data rfl hstep
    (Forms.AddSubShift.execSpec true true) [] rfl hf hocc hsinvSee real x
    (Loc.nzcv :: xFp x.Rd) (Forms.AddSubShift.writeResult true true x)
    (Forms.AddSubShift.result_frames true true x) (flagsMiss x.Rd) ?_ hw pc hu hu' hs
  change Forms.AddSubShift.execProg true true x = _ ∨
    ∃ ks, Forms.AddSubShift.execProg true true x = _
  unfold Forms.AddSubShift.execProg
  split
  · exact .inl rfl
  · exact .inr ⟨[3918, 3919, 3920], rfl⟩

/-- SUBS (extended register), including CMP. Taint NZCV and any written general register. -/
theorem ssubsExtend_decode_pair (hstep : Forms.AddSubExtend.Subs.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.AddSubExtend.Subs.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.AddSubExtend.Subs.Fields)
    (hw : ∀ s, sinv s → sinv { s with
      regs :=
        Forms.AddSubExtend.writeResult true true (Forms.AddSubExtend.Subs.operands x) s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.AddSubExtend.Subs.form s)
    (hu' : UserReady Forms.AddSubExtend.Subs.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (Loc.nzcv :: xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.AddSubExtend.Subs.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.AddSubExtend.Subs.data.encode x)) s s' := by
  refine sregisterResult_decode_pair Forms.AddSubExtend.Subs.data rfl hstep
    (Forms.AddSubExtend.execSpec true true Forms.AddSubExtend.Subs.operands)
      [] rfl hf hocc hsinvSee real x
    (Loc.nzcv :: xFp x.Rd)
      (Forms.AddSubExtend.writeResult true true (Forms.AddSubExtend.Subs.operands x))
    (Forms.AddSubExtend.frames true true (Forms.AddSubExtend.Subs.operands x))
      (flagsMiss x.Rd) ?_ hw pc hu hu' hs
  change Forms.AddSubExtend.execProg true true (Forms.AddSubExtend.Subs.operands x) = _ ∨
    ∃ ks, Forms.AddSubExtend.execProg true true (Forms.AddSubExtend.Subs.operands x) = _
  unfold Forms.AddSubExtend.execProg
  split
  · exact .inl rfl
  · exact .inr ⟨Forms.AddSubExtend.sites, rfl⟩

end IsaWitness.Forms.TwoRun
