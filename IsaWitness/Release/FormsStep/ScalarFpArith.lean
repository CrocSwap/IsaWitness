/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpBridgeAddSub
public import IsaWitness.Release.FormsStep.ScalarFpBridgeMulDiv
public import IsaWitness.Release.FormsStep.ScalarFpBridgeMulAdd

/-! # ScalarFpArith: FormData.Step for 5 Arith forms -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.ScalarFpArith
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpBridgeUnpack
open IsaWitness.Release.FormsStep.ScalarFpBridgeAddSub
open IsaWitness.Release.FormsStep.ScalarFpBridgeMulDiv
open IsaWitness.Release.FormsStep.ScalarFpBridgeMulAdd

private theorem faddProg_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (d n m : Fin 32) :
    Forms.ScalarFP.calculation fmt d n (Forms.ScalarFP.binaryOperands fmt n m)
      (fun args ctrl => Forms.ScalarFP.fpAdd (real := real) fmt args.1 args.2 ctrl true) =
    ScalarFpArith.faddProg real (toFormat fmt) d n m := by
  cases fmt <;> (
    unfold ScalarFpArith.faddProg
    apply calculation_eq _ d n _ _ rfl
    intro args ctrl; exact fpAdd_eq _ args.1 args.2 ctrl true)

private theorem fsubProg_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (d n m : Fin 32) :
    Forms.ScalarFP.calculation fmt d n (Forms.ScalarFP.binaryOperands fmt n m)
      (fun args ctrl => Forms.ScalarFP.fpSub (real := real) fmt args.1 args.2 ctrl true) =
    ScalarFpArith.fsubProg real (toFormat fmt) d n m := by
  cases fmt <;> (
    unfold ScalarFpArith.fsubProg
    apply calculation_eq _ d n _ _ rfl
    intro args ctrl; exact fpSub_eq _ args.1 args.2 ctrl true)

private theorem fmulProg_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (d n m : Fin 32) :
    Forms.ScalarFP.calculation fmt d n (Forms.ScalarFP.binaryOperands fmt n m)
      (fun args ctrl => Forms.ScalarFP.fpMul (real := real) fmt args.1 args.2 ctrl) =
    ScalarFpArith.fmulProg real (toFormat fmt) d n m := by
  cases fmt <;> (
    unfold ScalarFpArith.fmulProg
    apply calculation_eq _ d n _ _ rfl
    intro args ctrl; exact fpMul_eq _ args.1 args.2 ctrl)

private theorem fdivProg_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (d n m : Fin 32) :
    Forms.ScalarFP.calculation fmt d n (Forms.ScalarFP.binaryOperands fmt n m)
      (fun args ctrl => Forms.ScalarFP.fpDiv (real := real) fmt args.1 args.2 ctrl) =
    ScalarFpArith.fdivProg real (toFormat fmt) d n m := by
  cases fmt <;> (
    unfold ScalarFpArith.fdivProg
    apply calculation_eq _ d n _ _ rfl
    intro args ctrl; exact fpDiv_eq _ args.1 args.2 ctrl)

private theorem fmaddProg_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (d n m a : Fin 32) :
    Forms.ScalarFP.calculation fmt d a (Forms.ScalarFP.fusedOperands fmt a n m)
      (fun args ctrl =>
        Forms.ScalarFP.fpMulAdd (real := real) fmt args.1 args.2.1 args.2.2 ctrl true) =
    ScalarFpArith.fmaddProg real (toFormat fmt) d n m a := by
  cases fmt <;> (
    unfold ScalarFpArith.fmaddProg
    apply calculation_eq _ d a _ _ rfl
    intro args ctrl; exact fpMulAdd_eq _ args.1 args.2.1 args.2.2 ctrl true)

private theorem setRegs_run_eq {f : State → IsaWitness.ModelIface.Model.Regs →
    IsaWitness.ModelIface.Model.Regs} {locs : List Loc} {p₁ p₂ : Prog} {s : State}
    (h : ∀ s', p₁.run s' = p₂.run s') :
    (Prog.setRegs f locs p₁).run s = (Prog.setRegs f locs p₂).run s := by
  simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, set, MonadStateOf.set, EStateM.set, pure, EStateM.pure]
  exact h _

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl

private theorem arithBody_eq (bti : Bool) (see : Int) (ftype : BitVec 2)
    (p₁ : Forms.ScalarFP.Format → Prog) (p₂ : FpKit.Format → Prog)
    (hp : ∀ fmt, p₁ fmt = p₂ (toFormat fmt)) (s : State) :
    (Prog.setRegs (fun _ r => ArmFull.Register.SEE.set see r) [Loc.bInt ArmFull.Bank_Int.SEE]
      (ScalarFpArith.arithBody bti ftype p₂)).run s =
    (Prog.setRegs (fun _ r => ArmFull.Register.SEE.set see r) [Loc.bInt ArmFull.Bank_Int.SEE]
      (IsaWitness.Std.EodCases.eodW bti (Forms.ScalarFP.formatProgram ftype p₁))).run s := by
  rcases bit2_cases ftype with rfl | rfl | rfl | rfl
  · simp only [ScalarFpArith.arithBody, Forms.ScalarFP.formatProgram, FpKit.Format.select,
      Forms.ScalarFP.Format.select, BitVec.toNat_ofNat, Nat.reduceMod, hp, toFormat]
  · simp only [ScalarFpArith.arithBody, Forms.ScalarFP.formatProgram, FpKit.Format.select,
      Forms.ScalarFP.Format.select, BitVec.toNat_ofNat, Nat.reduceMod, hp, toFormat]
  · simp only [ScalarFpArith.arithBody, Forms.ScalarFP.formatProgram, FpKit.Format.select,
      Forms.ScalarFP.Format.select, FpKit.eodInvalid, BitVec.toNat_ofNat, Nat.reduceMod]
  · simp only [ScalarFpArith.arithBody, Forms.ScalarFP.formatProgram, FpKit.Format.select,
      Forms.ScalarFP.Format.select, FpKit.eodInvalid, BitVec.toNat_ofNat, Nat.reduceMod,
      hp, toFormat]
    apply setRegs_run_eq; intro s'; exact (eodW_testRegs_feat _ .FEAT_FP16 _ _ s').symm

private theorem arithBody_eq_false (see : Int) (ftype : BitVec 2)
    (p₁ : Forms.ScalarFP.Format → Prog) (p₂ : FpKit.Format → Prog)
    (hp : ∀ fmt, p₁ fmt = p₂ (toFormat fmt)) (s : State) :
    (Prog.setRegs (fun _ r => ArmFull.Register.SEE.set see r) [Loc.bInt ArmFull.Bank_Int.SEE]
      (ScalarFpArith.arithBody false ftype p₂)).run s =
    (Prog.setRegs (fun _ r => ArmFull.Register.SEE.set see r) [Loc.bInt ArmFull.Bank_Int.SEE]
      (Forms.ScalarFP.formatProgram ftype p₁)).run s :=
  arithBody_eq false see ftype p₁ p₂ hp s

private theorem arithBody_eq_true (see : Int) (ftype : BitVec 2)
    (p₁ : Forms.ScalarFP.Format → Prog) (p₂ : FpKit.Format → Prog)
    (hp : ∀ fmt, p₁ fmt = p₂ (toFormat fmt)) (s : State) :
    (Prog.setRegs (fun _ r => ArmFull.Register.SEE.set see r) [Loc.bInt ArmFull.Bank_Int.SEE]
      (ScalarFpArith.arithBody true ftype p₂)).run s =
    (Prog.setRegs (fun _ r => ArmFull.Register.SEE.set see r) [Loc.bInt ArmFull.Bank_Int.SEE]
      (Prog.test IsaWitness.Std.btiFault
        (Prog.call (fun s => Call.exc (Exc.branchTargetException (IsaWitness.Std.pcBits s)))
          fun _ => Forms.ScalarFP.formatProgram ftype p₁)
        (Forms.ScalarFP.formatProgram ftype p₁))).run s :=
  arithBody_eq true see ftype p₁ p₂ hp s

public theorem step_fadd_form : Forms.ScalarFP.Fadd.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fadd.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fadd.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fadd.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.Fadd.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fadd.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fadd.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realBti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fadd real _ pc (Forms.ScalarFP.Fadd.encode x) x.ftype x.rm x.rn x.rd
      s ready hb hmask h_ftype h_rm h_rn h_rd
    rw [h]
    simp only [IsaWitness.Forms.Impl.RealBtiStep.caseOff,
      IsaWitness.Forms.Impl.RealBtiStep.caseOn, IsaWitness.Forms.Impl.BtiStep.caseOff,
      IsaWitness.Forms.Impl.BtiStep.caseOn, IsaWitness.Forms.Impl.BtiStep.decodePrefix,
      IsaWitness.Forms.Impl.BtiStep.bumps,
      IsaWitness.Forms.Impl.BtiStep.seeFootprint, List.foldr,
      IsaWitness.Forms.Impl.RealBtiStep.ExecSpec.forCarrier,
      Forms.ScalarFP.LawfulStep.LawfulExecSpec.total, Case.ofLawful, dif_pos hlaw,
      Forms.ScalarFP.Fadd.exec, Forms.ScalarFP.Fadd.program,
      Forms.ScalarFP.Fadd.dst, Forms.ScalarFP.Fadd.srcN,
      Forms.ScalarFP.Fadd.srcM]
    first | (apply arithBody_eq_false; intro fmt) | (apply arithBody_eq_true; intro fmt)
    exact faddProg_eq real fmt _ _ _)

public theorem step_fsub_form : Forms.ScalarFP.Fsub.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fsub.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fsub.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fsub.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.Fsub.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fsub.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fsub.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realBti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fsub real _ pc (Forms.ScalarFP.Fsub.encode x) x.ftype x.rm x.rn x.rd
      s ready hb hmask h_ftype h_rm h_rn h_rd
    rw [h]
    simp only [IsaWitness.Forms.Impl.RealBtiStep.caseOff,
      IsaWitness.Forms.Impl.RealBtiStep.caseOn, IsaWitness.Forms.Impl.BtiStep.caseOff,
      IsaWitness.Forms.Impl.BtiStep.caseOn, IsaWitness.Forms.Impl.BtiStep.decodePrefix,
      IsaWitness.Forms.Impl.BtiStep.bumps,
      IsaWitness.Forms.Impl.BtiStep.seeFootprint, List.foldr,
      IsaWitness.Forms.Impl.RealBtiStep.ExecSpec.forCarrier,
      Forms.ScalarFP.LawfulStep.LawfulExecSpec.total, Case.ofLawful, dif_pos hlaw,
      Forms.ScalarFP.Fsub.exec, Forms.ScalarFP.Fsub.program,
      Forms.ScalarFP.Fsub.dst, Forms.ScalarFP.Fsub.srcN,
      Forms.ScalarFP.Fsub.srcM]
    first | (apply arithBody_eq_false; intro fmt) | (apply arithBody_eq_true; intro fmt)
    exact fsubProg_eq real fmt _ _ _)

public theorem step_fmul_form : Forms.ScalarFP.Fmul.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fmul.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fmul.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fmul.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fmul.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.Fmul.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fmul.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fmul.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fmul.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fmul.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fmul.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realBti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fmul real _ pc (Forms.ScalarFP.Fmul.encode x) x.ftype x.rm x.rn x.rd
      s ready hb hmask h_ftype h_rm h_rn h_rd
    rw [h]
    simp only [IsaWitness.Forms.Impl.RealBtiStep.caseOff,
      IsaWitness.Forms.Impl.RealBtiStep.caseOn, IsaWitness.Forms.Impl.BtiStep.caseOff,
      IsaWitness.Forms.Impl.BtiStep.caseOn, IsaWitness.Forms.Impl.BtiStep.decodePrefix,
      IsaWitness.Forms.Impl.BtiStep.bumps,
      IsaWitness.Forms.Impl.BtiStep.seeFootprint, List.foldr,
      IsaWitness.Forms.Impl.RealBtiStep.ExecSpec.forCarrier,
      Forms.ScalarFP.LawfulStep.LawfulExecSpec.total, Case.ofLawful, dif_pos hlaw,
      Forms.ScalarFP.Fmul.exec, Forms.ScalarFP.Fmul.program,
      Forms.ScalarFP.Fmul.dst, Forms.ScalarFP.Fmul.srcN,
      Forms.ScalarFP.Fmul.srcM]
    first | (apply arithBody_eq_false; intro fmt) | (apply arithBody_eq_true; intro fmt)
    exact fmulProg_eq real fmt _ _ _)

public theorem step_fdiv_form : Forms.ScalarFP.Fdiv.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fdiv.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fdiv.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fdiv.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fdiv.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.Fdiv.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fdiv.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fdiv.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fdiv.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fdiv.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fdiv.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realBti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fdiv real _ pc (Forms.ScalarFP.Fdiv.encode x) x.ftype x.rm x.rn x.rd
      s ready hb hmask h_ftype h_rm h_rn h_rd
    rw [h]
    simp only [IsaWitness.Forms.Impl.RealBtiStep.caseOff,
      IsaWitness.Forms.Impl.RealBtiStep.caseOn, IsaWitness.Forms.Impl.BtiStep.caseOff,
      IsaWitness.Forms.Impl.BtiStep.caseOn, IsaWitness.Forms.Impl.BtiStep.decodePrefix,
      IsaWitness.Forms.Impl.BtiStep.bumps,
      IsaWitness.Forms.Impl.BtiStep.seeFootprint, List.foldr,
      IsaWitness.Forms.Impl.RealBtiStep.ExecSpec.forCarrier,
      Forms.ScalarFP.LawfulStep.LawfulExecSpec.total, Case.ofLawful, dif_pos hlaw,
      Forms.ScalarFP.Fdiv.exec, Forms.ScalarFP.Fdiv.program,
      Forms.ScalarFP.Fdiv.dst, Forms.ScalarFP.Fdiv.srcN,
      Forms.ScalarFP.Fdiv.srcM]
    first | (apply arithBody_eq_false; intro fmt) | (apply arithBody_eq_true; intro fmt)
    exact fdivProg_eq real fmt _ _ _)

public theorem step_fmadd_form : Forms.ScalarFP.Fmadd.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fmadd.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fmadd.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fmadd.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fmadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.Fmadd.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fmadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ra : fld (Forms.ScalarFP.Fmadd.encode x) 10 5 = x.ra := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fmadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fmadd.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fmadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fmadd.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fmadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realBti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fmadd real _ pc (Forms.ScalarFP.Fmadd.encode x) x.ftype x.rm x.ra x.rn
      x.rd s ready hb hmask h_ftype h_rm h_ra h_rn h_rd
    rw [h]
    simp only [IsaWitness.Forms.Impl.RealBtiStep.caseOff,
      IsaWitness.Forms.Impl.RealBtiStep.caseOn, IsaWitness.Forms.Impl.BtiStep.caseOff,
      IsaWitness.Forms.Impl.BtiStep.caseOn, IsaWitness.Forms.Impl.BtiStep.decodePrefix,
      IsaWitness.Forms.Impl.BtiStep.bumps,
      IsaWitness.Forms.Impl.BtiStep.seeFootprint, List.foldr,
      IsaWitness.Forms.Impl.RealBtiStep.ExecSpec.forCarrier,
      Forms.ScalarFP.LawfulStep.LawfulExecSpec.total, Case.ofLawful, dif_pos hlaw,
      Forms.ScalarFP.Fmadd.exec, Forms.ScalarFP.Fmadd.program,
      Forms.ScalarFP.Fmadd.dst, Forms.ScalarFP.Fmadd.srcN,
      Forms.ScalarFP.Fmadd.srcM, Forms.ScalarFP.Fmadd.srcA]
    first | (apply arithBody_eq_false; intro fmt) | (apply arithBody_eq_true; intro fmt)
    exact fmaddProg_eq real fmt _ _ _ _)

end IsaWitness.Release.FormsStep.ScalarFpArith
