/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.AluWord
public import IsaWitness.Release.Export.TwoRunSubs

public section
namespace IsaWitness.Release.TwoRun.AluWord
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.FormsStepDataProcRegA
set_option autoImplicit false
variable {I : State → Prop} {real : Type} [SailReal real] [SailReal.Laws real]
variable {pub : List Loc} {pubMem : Nat → Prop} {R : State → Prop}


/-- Execute valid shifted-register SUBS. The invariant must tolerate the flag update. -/
theorem aluWord_subsShift (x : Impl.Forms.AddSubShift.Fields)
    (hx : Impl.Forms.AddSubShift.bad x = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hocc : SInvOccIndep I)
    (hsee : ∀ s, I s → I { s with
      regs :=
        Register.SEE.set Impl.Forms.AddSubShift.Subs.form.seeIndex s.regs })
    (hw : ∀ s, I s → I { s with regs := Impl.Forms.AddSubShift.writeResult true true x s.regs })
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hR : ∀ s, R s → UserReady Impl.Forms.AddSubShift.Subs.form s ∧ s.regs.PSTATE.BTYPE = 0#2) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Loc.nzcv :: Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Subs.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Subs.data.encode x)) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  refine decodeExecute_spair_of_srule_R Impl.Forms.AddSubShift.Subs.data.encode x hpc
    (fun s _ hr => (hR s hr).1) hhalt ?_ ?_
  · intro pc s e t _ hr he
    have hp : NoFailProg ((Impl.Forms.AddSubShift.execSpec true true).prog x) :=
      addSubShift_noFail true true x hx
    obtain ⟨u, hu⟩ := btiStep_decode_ok (real := real) rfl step_subs_shift_data x pc
      (hR s hr).1 (btiFault_of_btype (hR s hr).2) hp
    rw [hu] at he
    cases he
  · exact fun pc _ _ hu hu' hs =>
      ssubsShift_decode_pair step_subs_shift_data hf hocc hsee real x hw pc hu hu' hs

/-- Execute valid extended-register SUBS. The invariant must tolerate the flag update. -/
theorem aluWord_subsExtend (x : Impl.Forms.AddSubExtend.Subs.Fields)
    (hx : Impl.Forms.AddSubExtend.bad (Impl.Forms.AddSubExtend.Subs.operands x) = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hocc : SInvOccIndep I)
    (hsee : ∀ s, I s → I { s with
      regs :=
        Register.SEE.set Impl.Forms.AddSubExtend.Subs.form.seeIndex s.regs })
    (hw : ∀ s, I s → I { s with
      regs :=
        Impl.Forms.AddSubExtend.writeResult true true
        (Impl.Forms.AddSubExtend.Subs.operands x) s.regs })
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hR : ∀ s, R s → UserReady Impl.Forms.AddSubExtend.Subs.form s ∧ s.regs.PSTATE.BTYPE = 0#2) :
    SPairM Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Loc.nzcv :: Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubExtend.Subs.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubExtend.Subs.data.encode x)) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  refine decodeExecute_spair_of_srule_R Impl.Forms.AddSubExtend.Subs.data.encode x hpc
    (fun s _ hr => (hR s hr).1) hhalt ?_ ?_
  · intro pc s e t _ hr he
    have hp : NoFailProg
      ((Impl.Forms.AddSubExtend.execSpec true true Impl.Forms.AddSubExtend.Subs.operands).prog x) :=
      by
      change NoFailProg (Impl.Forms.AddSubExtend.execProg true true _)
      simp only [Impl.Forms.AddSubExtend.execProg, hx, Bool.false_eq_true, ↓reduceIte]
      exact NoFailProg.bumps (.setRegs .done) _
    obtain ⟨u, hu⟩ := btiStep_decode_ok (real := real) rfl step_subs_ext_data x pc
      (hR s hr).1 (btiFault_of_btype (hR s hr).2) hp
    rw [hu] at he
    cases he
  · exact fun pc _ _ hu hu' hs =>
      ssubsExtend_decode_pair step_subs_ext_data hf hocc hsee real x hw pc hu hu' hs

end IsaWitness.Release.TwoRun.AluWord
