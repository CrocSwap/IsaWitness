/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpDecodeBttSources
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdShiftRetry
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.FpAccessNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ProgramBtt
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ProgramBtt
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpMoveNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpMoveNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpRoundedNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpRoundedNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpEffectNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpEffectNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! Branch-state preservation for scalar floating-point comparison, conversion and general-register
    move decoders. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms IsaWitness.Std.Forms.ScalarFP IsaWitness.Std.SimdAccess
open IsaWitness.Std.Regime IsaWitness.Std.Exception

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

open IsaWitness.Std.UserView.Btt
variable {P : Regs → Prop}

theorem fcmp_btt {real : Type} [SailReal real] (x : Fcmp.Fields) (s : State)
    (ready : UserReady Fcmp.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fcmp.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fcmp.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcmp.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fcmp.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fcmp.form.seeIndex s.regs}
  have source := Fcmp.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply boundProgram_btt (form := Fcmp.form) (Fcmp.encode x) s step (Fcmp.body real bti x) t source
    ((Fcmp.binding x).dispatch real _ s (BtiStep.ready_see Fcmp.form s ready))
    (BttAuto.ArmFull.Functions.decode_fcmp_float_aarch64_instrs_float_compare_uncond (real := real)
     (0#1 +++ x.zero) x.rn x.rm x.ftype)
  apply formatDecode_noME x.ftype (Fcmp.valid real bti · x) (Fcmp.invalid bti) t
  · intro fmt
    apply eodProgram_noME bti _ t rfl taken
    intro _
    exact compareProgram_noME (real := real) (Fcmp.selection x) fmt (Fcmp.srcN x) (Fcmp.srcM x)
      false t (ReadyBtiStep.preparedConfig ready _ []) access edges scope
  · exact eodProgram_noME bti _ t rfl taken (fun _ => undefinedProgram_noME t)


theorem fcmpe_btt {real : Type} [SailReal real] (x : Fcmpe.Fields) (s : State)
    (ready : UserReady Fcmpe.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fcmpe.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fcmpe.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcmpe.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fcmpe.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fcmpe.form.seeIndex s.regs}
  have source := Fcmpe.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply boundProgram_btt (form := Fcmpe.form) (Fcmpe.encode x) s step (Fcmpe.body real bti x) t
      source
    ((Fcmpe.binding x).dispatch real _ s (BtiStep.ready_see Fcmpe.form s ready))
    (BttAuto.ArmFull.Functions.decode_fcmpe_float_aarch64_instrs_float_compare_uncond
     (real := real) (1#1 +++ x.zero) x.rn x.rm x.ftype)
  apply formatDecode_noME x.ftype (Fcmpe.valid real bti · x) (Fcmpe.invalid bti) t
  · intro fmt
    apply eodProgram_noME bti _ t rfl taken
    intro _
    exact compareProgram_noME (real := real) (Fcmpe.selection x) fmt (Fcmpe.srcN x) (Fcmpe.srcM x)
      true t (ReadyBtiStep.preparedConfig ready _ []) access edges scope
  · exact eodProgram_noME bti _ t rfl taken (fun _ => undefinedProgram_noME t)


theorem fccmp_btt {real : Type} [SailReal real] (x : Fccmp.Fields) (s : State)
    (ready : UserReady Fccmp.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fccmp.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fccmp.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fccmp.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fccmp.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fccmp.form.seeIndex s.regs}
  have source := Fccmp.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply boundProgram_btt (form := Fccmp.form) (Fccmp.encode x) s step (Fccmp.body real bti x) t
      source
    ((Fccmp.binding x).dispatch real _ s (BtiStep.ready_see Fccmp.form s ready))
    (BttAuto.ArmFull.Functions.decode_fccmp_float_aarch64_instrs_float_compare_cond (real := real)
     x.nzcv 0#1 x.rn x.cond x.rm x.ftype)
  apply formatDecode_noME x.ftype (Fccmp.valid real bti · x) (Fccmp.invalid bti) t
  · intro fmt
    apply eodProgram_noME bti _ t rfl taken
    intro _
    exact compareProgram_noME (real := real) (Fccmp.selection x) fmt (Fccmp.srcN x) (Fccmp.srcM x)
      false t (ReadyBtiStep.preparedConfig ready _ []) access edges scope
  · exact eodProgram_noME bti _ t rfl taken (fun _ => undefinedProgram_noME t)


theorem fcvtzs_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Fcvtzs.Fields)
    (s : State)
    (ready : UserReady Fcvtzs.form s) (step : StepReady s)
    (access : FpAccessEdge
      (BtiStep.bumpsState Fcvtzs.sites
       {s with regs := Register.SEE.set Fcvtzs.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState Fcvtzs.sites
       {s with regs := Register.SEE.set Fcvtzs.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcvtzs.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fcvtzs.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set Fcvtzs.form.seeIndex s.regs}
  let t := BtiStep.bumpsState Fcvtzs.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Fcvtzs.encode x) : SailM Unit) s =
      (Fcvtzs.tail real bti x).run t := by
    rw [(Fcvtzs.binding x).dispatch real _ s (BtiStep.ready_see Fcvtzs.form s ready)]
    have runBody := Fcvtzs.decode_run real bti x decoded rfl
        (ReadyBtiStep.preparedConfig ready _ [])
    rw [Fcvtzs.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply boundProgram_btt (form := Fcvtzs.form) (Fcvtzs.encode x) s step _ t dispatch
    ((Fcvtzs.binding x).dispatch real _ s (BtiStep.ready_see Fcvtzs.form s ready))
    (BttAuto.ArmFull.Functions.decode_fcvtzs_float_int_aarch64_instrs_float_convert_int
     (real := real) x.rd x.rn 0#3 3#2 x.ftype x.sf)
  have enabled : featureAt t.regs .FEAT_BTI = bti := by
    rw [show t.regs = decoded.regs from BtiStep.bumpsState_regs _ _]
    rfl
  have scopeT : P t.regs := (BtiStep.bumpsState_regs _ _).symm ▸ scope
  apply formatDecode_noME x.ftype (Fcvtzs.valid real bti · x) (ToIntForms.invalid bti) t
  · intro fmt
    exact eodProgram_noME bti _ t enabled taken (fun _ =>
      toIntProgram_noME (real := real) fmt (Fcvtzs.size x) x.rd (Fcvtzs.src x) false t
        (ReadyBtiStep.preparedConfig ready _ Fcvtzs.sites) access edges scopeT)
  · exact eodProgram_noME bti _ t enabled taken (fun _ => undefinedProgram_noME t)


theorem fcvtzu_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Fcvtzu.Fields)
    (s : State)
    (ready : UserReady Fcvtzu.form s) (step : StepReady s)
    (access : FpAccessEdge
      (BtiStep.bumpsState Fcvtzu.sites
       {s with regs := Register.SEE.set Fcvtzu.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState Fcvtzu.sites
       {s with regs := Register.SEE.set Fcvtzu.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcvtzu.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fcvtzu.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set Fcvtzu.form.seeIndex s.regs}
  let t := BtiStep.bumpsState Fcvtzu.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Fcvtzu.encode x) : SailM Unit) s =
      (Fcvtzu.tail real bti x).run t := by
    rw [(Fcvtzu.binding x).dispatch real _ s (BtiStep.ready_see Fcvtzu.form s ready)]
    have runBody := Fcvtzu.decode_run real bti x decoded rfl
        (ReadyBtiStep.preparedConfig ready _ [])
    rw [Fcvtzu.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply boundProgram_btt (form := Fcvtzu.form) (Fcvtzu.encode x) s step _ t dispatch
    ((Fcvtzu.binding x).dispatch real _ s (BtiStep.ready_see Fcvtzu.form s ready))
    (BttAuto.ArmFull.Functions.decode_fcvtzu_float_int_aarch64_instrs_float_convert_int
     (real := real) x.rd x.rn 1#3 3#2 x.ftype x.sf)
  have enabled : featureAt t.regs .FEAT_BTI = bti := by
    rw [show t.regs = decoded.regs from BtiStep.bumpsState_regs _ _]
    rfl
  have scopeT : P t.regs := (BtiStep.bumpsState_regs _ _).symm ▸ scope
  apply formatDecode_noME x.ftype (Fcvtzu.valid real bti · x) (ToIntForms.invalid bti) t
  · intro fmt
    exact eodProgram_noME bti _ t enabled taken (fun _ =>
      toIntProgram_noME (real := real) fmt (Fcvtzu.size x) x.rd (Fcvtzu.src x) true t
        (ReadyBtiStep.preparedConfig ready _ Fcvtzu.sites) access edges scopeT)
  · exact eodProgram_noME bti _ t enabled taken (fun _ => undefinedProgram_noME t)


theorem fcvt_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Fcvt.Fields) (s : State)
    (ready : UserReady Fcvt.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fcvt.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fcvt.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcvt.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fcvt.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fcvt.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Fcvt.encode x) : SailM Unit) s =
      (Fcvt.tail real bti x).run t := by
    rw [(Fcvt.binding x).dispatch real _ s (BtiStep.ready_see Fcvt.form s ready)]
    have body := Fcvt.decode_run real bti x t rfl cfg
    rw [Fcvt.body, Case.ofLawful_prog] at body
    exact body
  apply boundProgram_btt (form := Fcvt.form) (Fcvt.encode x) s step _ t dispatch
    ((Fcvt.binding x).dispatch real _ s (BtiStep.ready_see Fcvt.form s ready))
    (BttAuto.ArmFull.Functions.decode_fcvt_float_aarch64_instrs_float_convert_fp (real := real)
     x.rd x.rn x.opc x.ftype)
  cases formats : Fcvt.formats x with
  | none =>
    simp only [Fcvt.tail, formats]
    exact eodProgram_noME bti _ t rfl taken (fun _ => undefinedProgram_noME t)
  | some pair =>
    rcases pair with ⟨src, dst⟩
    simp only [Fcvt.tail, formats]
    apply eodProgram_noME bti _ t rfl taken
    intro _
    exact calculation_noME dst (Fcvt.dst x) (Fcvt.dst x) (SimdReg.readV (Fcvt.src x) src.bits)
      (Precision.convert (real := real) src dst) t cfg access edges scope
          (precisionConvert_raises src dst)


theorem scvtf_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Scvtf.Fields) (s : State)
    (ready : UserReady Scvtf.form s) (step : StepReady s)
    (access : FpAccessEdge
      (BtiStep.bumpsState Scvtf.sites {s with regs := Register.SEE.set Scvtf.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState Scvtf.sites {s with regs := Register.SEE.set Scvtf.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Scvtf.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Scvtf.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set Scvtf.form.seeIndex s.regs}
  let t := BtiStep.bumpsState Scvtf.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Scvtf.encode x) : SailM Unit) s =
      (Scvtf.tail real bti x).run t := by
    rw [(Scvtf.binding x).dispatch real _ s (BtiStep.ready_see Scvtf.form s ready)]
    have runBody := Scvtf.decode_run real bti x decoded rfl (ReadyBtiStep.preparedConfig ready _ [])
    rw [Scvtf.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply boundProgram_btt (form := Scvtf.form) (Scvtf.encode x) s step _ t dispatch
    ((Scvtf.binding x).dispatch real _ s (BtiStep.ready_see Scvtf.form s ready))
    (BttAuto.ArmFull.Functions.decode_scvtf_float_int_aarch64_instrs_float_convert_int
     (real := real) x.rd x.rn 2#3 0#2 x.ftype x.sf)
  have enabled : featureAt t.regs .FEAT_BTI = bti := by
    rw [show t.regs = decoded.regs from BtiStep.bumpsState_regs _ _]
    rfl
  have scopeT : P t.regs := (BtiStep.bumpsState_regs _ _).symm ▸ scope
  apply formatDecode_noME x.ftype (Scvtf.valid real bti · x) (ConvertForms.invalid bti) t
  · intro fmt
    exact eodProgram_noME bti _ t enabled taken (fun _ =>
      convertProgram_noME (real := real) fmt (Scvtf.size x) (Scvtf.dst x) x.rn false t
        (ReadyBtiStep.preparedConfig ready _ Scvtf.sites) access edges scopeT)
  · exact eodProgram_noME bti _ t enabled taken (fun _ => undefinedProgram_noME t)


theorem ucvtf_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Ucvtf.Fields) (s : State)
    (ready : UserReady Ucvtf.form s) (step : StepReady s)
    (access : FpAccessEdge
      (BtiStep.bumpsState Ucvtf.sites {s with regs := Register.SEE.set Ucvtf.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState Ucvtf.sites {s with regs := Register.SEE.set Ucvtf.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Ucvtf.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Ucvtf.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set Ucvtf.form.seeIndex s.regs}
  let t := BtiStep.bumpsState Ucvtf.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Ucvtf.encode x) : SailM Unit) s =
      (Ucvtf.tail real bti x).run t := by
    rw [(Ucvtf.binding x).dispatch real _ s (BtiStep.ready_see Ucvtf.form s ready)]
    have runBody := Ucvtf.decode_run real bti x decoded rfl (ReadyBtiStep.preparedConfig ready _ [])
    rw [Ucvtf.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply boundProgram_btt (form := Ucvtf.form) (Ucvtf.encode x) s step _ t dispatch
    ((Ucvtf.binding x).dispatch real _ s (BtiStep.ready_see Ucvtf.form s ready))
    (BttAuto.ArmFull.Functions.decode_ucvtf_float_int_aarch64_instrs_float_convert_int
     (real := real) x.rd x.rn 3#3 0#2 x.ftype x.sf)
  have enabled : featureAt t.regs .FEAT_BTI = bti := by
    rw [show t.regs = decoded.regs from BtiStep.bumpsState_regs _ _]
    rfl
  have scopeT : P t.regs := (BtiStep.bumpsState_regs _ _).symm ▸ scope
  apply formatDecode_noME x.ftype (Ucvtf.valid real bti · x) (ConvertForms.invalid bti) t
  · intro fmt
    exact eodProgram_noME bti _ t enabled taken (fun _ =>
      convertProgram_noME (real := real) fmt (Ucvtf.size x) (Ucvtf.dst x) x.rn true t
        (ReadyBtiStep.preparedConfig ready _ Ucvtf.sites) access edges scopeT)
  · exact eodProgram_noME bti _ t enabled taken (fun _ => undefinedProgram_noME t)


theorem fmovGen_btt {real : Type} [SailReal real] [SailReal.Laws real]
    (x : FmovGen.Fields) (s : State) (ready : UserReady FmovGen.form s) (step : StepReady s)
    (access : FpAccessEdge
      (BtiStep.bumpsState FmovGen.sites
       {s with regs := Register.SEE.set FmovGen.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState FmovGen.sites
       {s with regs := Register.SEE.set FmovGen.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (FmovGen.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set FmovGen.form.seeIndex s.regs}
  let t := BtiStep.bumpsState FmovGen.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (FmovGen.encode x) : SailM Unit) s =
      (FmovGen.tail bti x).run t := by
    rw [(FmovGen.binding x).dispatch real _ s (BtiStep.ready_see FmovGen.form s ready)]
    have runBody := FmovGen.decode_run real bti x decoded rfl
        (ReadyBtiStep.preparedConfig ready _ [])
    rw [FmovGen.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply boundProgram_btt (form := FmovGen.form) (FmovGen.encode x) s step _ t dispatch
    ((FmovGen.binding x).dispatch real _ s (BtiStep.ready_see FmovGen.form s ready))
    (BttAuto.ArmFull.Functions.decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real) x.rd x.rn (3#2 +++ x.o) (0#1 +++ x.r)
      x.ftype x.sf)
  have enabled : featureAt t.regs .FEAT_BTI = bti := by
    rw [show t.regs = decoded.regs from BtiStep.bumpsState_regs _ _]
    rfl
  have accept (kind : FmovGen.Kind) :
      NoME (FmovGen.valid bti kind x).run t ∧ NoSee ((FmovGen.valid bti kind x).run t) :=
    eodProgram_noME bti _ t enabled taken (fun _ =>
      fmovGenProgram_noME kind (x.o == 1#1) x.rd x.rn t
        (ReadyBtiStep.preparedConfig ready _ FmovGen.sites) access)
  have reject : NoME (FmovGen.invalid bti).run t ∧ NoSee ((FmovGen.invalid bti).run t) :=
    eodProgram_noME bti _ t enabled taken (fun _ => undefinedProgram_noME t)
  let kind := if x.sf == 1#1 then FmovGen.Kind.halfX else FmovGen.Kind.halfW
  let half := testRegs (fun r => featureAt r .FEAT_FP16) (FmovGen.valid bti kind x)
      (FmovGen.invalid bti)
  have halfChecked : NoME half.run t ∧ NoSee (half.run t) := by
    cases h : featureAt t.regs .FEAT_FP16
    · have exactRun : half.run t = (FmovGen.invalid bti).run t := by
        simp only [half, testRegs, Prog.run_test, h, Bool.false_eq_true, ↓reduceIte]
      exact outcomes_of_eq exactRun reject
    · have exactRun : half.run t = (FmovGen.valid bti kind x).run t := by
        simp only [half, testRegs, Prog.run_test, h, ↓reduceIte]
      exact outcomes_of_eq exactRun (accept kind)
  unfold FmovGen.tail
  repeat' first | exact halfChecked | exact accept _ | exact reject | (split)


end IsaWitness.Std.UserView.Decode
end
