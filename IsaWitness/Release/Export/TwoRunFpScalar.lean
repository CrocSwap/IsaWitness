/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunFpValueGeneral
public import IsaWitness.Release.Export.TwoRunFmov
public import IsaWitness.Release.Export.TwoRunVectorLane
public import IsaWitness.Release.Export.FpValueSingleUnary
public import IsaWitness.Release.Export.FpValueUnary
public import IsaWitness.Release.Export.FpValueSingleSum
public import IsaWitness.Release.Export.FpValueSingleProduct
public import IsaWitness.Release.Export.FpValueSum
public import IsaWitness.Release.Export.FpValueProduct
public import IsaWitness.Release.Export.FpValueSinglePrecision
public import IsaWitness.Forms.Export.InstructionFacts.ScalarFP.Data6

/-! Single and double scalar programs and their register results, with access and branch checks explicit.
The value theorems speak only of the result named.
That everything else but FPSR stays as it was is not said here. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunFpScalar
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Release.Export FpValue FpValueSingle
open IsaWitness.Forms.Impl.SimdReg IsaWitness.Forms.Impl.EodCases
open IsaWitness.Release.TwoRun.Simd (FPAccess)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

private theorem enabled (s : State) (access : FPAccess s.regs) (p : Prog) (Q : State → Prop)
    (k : ∀ u : State, u.regs = s.regs → ∃ t : State, p.run u = .ok () t ∧ Q t) :
    ∃ t : State, (IsaWitness.Forms.Impl.SimdAccess.checkFpen p).run s = .ok () t ∧ Q t := by
  obtain ⟨u, run, regs, _⟩ := _root_.IsaWitness.Release.Export.TwoRunSimdSteps.checkFpen p s access
  obtain ⟨t, eq, post⟩ := k u regs
  exact ⟨t, run.trans eq, post⟩

private theorem runSites (xs : List Nat) (p : Prog) (s : State) :
    (IsaWitness.Forms.Impl.BtiStep.bumps xs p).run s = p.run (IsaWitness.Std.BtiStep.bumpsState xs s) := by
  change (IsaWitness.Std.BtiStep.bumps xs p).run s = _
  rw [IsaWitness.Std.BtiStep.run_bumps]

private theorem finishWrite (fmt : Format) (d : Fin 32) (v : BitVec fmt.bits) (s : State) :
    ∃ t : State, (finish fmt d 0 v).run s = .ok () t ∧
        (t.regs._Z[d]).extractLsb' 0 128 = v.zeroExtend 128 ∧
        ((t.regs._Z[d]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have low : finish fmt d 0 v = writeV d (fun _ => v.zeroExtend 128) :=
    congrArg (fun x : BitVec 128 => writeV d (fun _ => x)) (insertLow fmt v)
  rw [low]
  refine ⟨_, _root_.IsaWitness.Release.Export.TwoRunSimdSteps.writeRun d (fun _ => v.zeroExtend 128) s, ?_⟩
  rw [_root_.IsaWitness.Release.Export.TwoRunSimdSteps.lanes, if_pos rfl]
  rw [show (v.zeroExtend 128).zeroExtend 128 = v.zeroExtend 128 by simp]
  exact ⟨rfl, TwoRunVectorLane.narrow_high v (by cases fmt <;> decide)⟩

private theorem calculateWrite {α : Type} (fmt : Format) (d src : Fin 32)
    (args : ArmFull.Regs → α) (op : α → BitVec 64 → Effects (BitVec fmt.bits))
    (s : State) (access : FPAccess s.regs) (ctrl : s.regs.FPCR = 0#64)
    (v : BitVec fmt.bits) (path : EveryPath (op (args s.regs) 0#64) (· = v)) :
    ∃ t : State, (calculation fmt d src args op).run s = .ok () t ∧
        (t.regs._Z[d]).extractLsb' 0 128 = v.zeroExtend 128 ∧
        ((t.regs._Z[d]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  unfold calculation
  apply enabled s access
  intro u regs
  have zero : fpcrAt s.regs = 0#64 := by simp [fpcrAt, ctrl]
  rw [IsaWitness.Std.Prog.run_peek, IsaWitness.Std.Prog.run_peek, regs, zero]
  let next := fun seed : BitVec 128 => Prog.peek fpcrAt fun current =>
    (op (args s.regs) current).lower (finish fmt d seed)
  let k := fun merge : Bool =>
    if merge then Prog.peek (readV src 128) next else next 0
  obtain ⟨w, same, run⟩ := merging 0#64 rfl k u
  change ∃ t : State, (askMerging (fun _ => 0#64) k).run u = .ok () t ∧ _
  rw [run]
  have current : fpcrAt w.regs = 0#64 := by
    obtain ⟨f, hw⟩ := same.regs
    rw [hw]
    change fpcrAt u.regs = _
    rw [regs, zero]
  change ∃ t : State, (next 0).run w = .ok () t ∧ _
  unfold next
  rw [IsaWitness.Std.Prog.run_peek, current]
  obtain ⟨y, t, hy, _, eq⟩ := lower_run _ (finish fmt d 0) _ path w
  subst y
  rw [eq]
  exact finishWrite _ _ _ t

/-- FABS writes the single or double result with a clear upper half at FPCR zero and leaves FPSR open. -/
theorem fabs_program (w : FpWidth) (bti : Bool) (d n : BitVec 5) :
    Fabs.body Rat bti ⟨w.code,n,d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps [4107] (eodW bti (Sign.program Rat false w.fmt d.toFin n.toFin)) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault (IsaWitness.Std.BtiStep.bumpsState [4107] s) = false) →
      ∃ t : State, (Fabs.body Rat bti ⟨w.code,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (match w with
          | .d => (doubleAbs (readV n.toFin 64 s.regs)).zeroExtend 128
          | .s => (floatAbs (readV n.toFin 32 s.regs)).zeroExtend 128) ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have step : Fabs.body Rat bti ⟨w.code,n,d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps [4107] (eodW bti (Sign.program Rat false w.fmt d.toFin n.toFin)) := by
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl safe
  rw [step, runSites]
  have pass (p : Prog) : (eodW bti p).run (IsaWitness.Std.BtiStep.bumpsState [4107] s) = p.run (IsaWitness.Std.BtiStep.bumpsState [4107] s) := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  have regs := IsaWitness.Std.BtiStep.bumpsState_regs [4107] s
  have acc : FPAccess (IsaWitness.Std.BtiStep.bumpsState [4107] s).regs := by rw [regs]; exact access
  have cr : (IsaWitness.Std.BtiStep.bumpsState [4107] s).regs.FPCR = 0#64 := by rw [regs]; exact ctrl
  unfold Sign.program
  cases w
  · simp only [FpWidth.fmt]
    refine calculateWrite _ _ _ _ _ (IsaWitness.Std.BtiStep.bumpsState [4107] s) acc cr _ ?_
    simp only [regs]
    exact doubleAbs_everyPath _
  · simp only [FpWidth.fmt]
    refine calculateWrite _ _ _ _ _ (IsaWitness.Std.BtiStep.bumpsState [4107] s) acc cr _ ?_
    simp only [regs]
    exact floatAbs_everyPath _

/-- FNEG writes the single or double result with a clear upper half at FPCR zero and leaves FPSR open. -/
theorem fneg_program (w : FpWidth) (bti : Bool) (d n : BitVec 5) :
    Fneg.body Rat bti ⟨w.code,n,d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps [4109] (eodW bti (Sign.program Rat true w.fmt d.toFin n.toFin)) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault (IsaWitness.Std.BtiStep.bumpsState [4109] s) = false) →
      ∃ t : State, (Fneg.body Rat bti ⟨w.code,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (match w with
          | .d => (doubleNeg (readV n.toFin 64 s.regs)).zeroExtend 128
          | .s => (floatNeg (readV n.toFin 32 s.regs)).zeroExtend 128) ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have step : Fneg.body Rat bti ⟨w.code,n,d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps [4109] (eodW bti (Sign.program Rat true w.fmt d.toFin n.toFin)) := by
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl safe
  rw [step, runSites]
  have pass (p : Prog) : (eodW bti p).run (IsaWitness.Std.BtiStep.bumpsState [4109] s) = p.run (IsaWitness.Std.BtiStep.bumpsState [4109] s) := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  have regs := IsaWitness.Std.BtiStep.bumpsState_regs [4109] s
  have acc : FPAccess (IsaWitness.Std.BtiStep.bumpsState [4109] s).regs := by rw [regs]; exact access
  have cr : (IsaWitness.Std.BtiStep.bumpsState [4109] s).regs.FPCR = 0#64 := by rw [regs]; exact ctrl
  unfold Sign.program
  cases w
  · simp only [FpWidth.fmt]
    refine calculateWrite _ _ _ _ _ (IsaWitness.Std.BtiStep.bumpsState [4109] s) acc cr _ ?_
    simp only [regs]
    exact doubleNeg_everyPath _
  · simp only [FpWidth.fmt]
    refine calculateWrite _ _ _ _ _ (IsaWitness.Std.BtiStep.bumpsState [4109] s) acc cr _ ?_
    simp only [regs]
    exact floatNeg_everyPath _

/-- FADD writes the single or double result with a clear upper half at FPCR zero and leaves FPSR open. -/
theorem fadd_program (w : FpWidth) (d n m : BitVec 5) :
    Fadd.exec.total.prog Rat ⟨w.code,m,n,d⟩ =
      calculation w.fmt d.toFin n.toFin (binaryOperands w.fmt n.toFin m.toFin)
        (fun a c => fpAdd (real := Rat) w.fmt a.1 a.2 c true) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      ∃ t : State, (Fadd.exec.total.prog Rat ⟨w.code,m,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (match w with
          | .d => (doubleAdd (readV n.toFin 64 s.regs) (readV m.toFin 64 s.regs)).zeroExtend 128
          | .s => (floatAdd (readV n.toFin 32 s.regs) (readV m.toFin 32 s.regs)).zeroExtend 128) ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have step : Fadd.exec.total.prog Rat ⟨w.code,m,n,d⟩ =
      calculation w.fmt d.toFin n.toFin (binaryOperands w.fmt n.toFin m.toFin)
        (fun a c => fpAdd (real := Rat) w.fmt a.1 a.2 c true) := by
    simp only [LawfulStep.LawfulExecSpec.total, IsaWitness.Forms.Impl.Case.ofLawful_prog]
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl
  rw [step]
  cases w
  · simp only [FpWidth.fmt]
    refine calculateWrite _ _ _ _ _ s access ctrl _ ?_
    exact doubleAdd_everyPath _ _
  · simp only [FpWidth.fmt]
    refine calculateWrite _ _ _ _ _ s access ctrl _ ?_
    exact floatAdd_everyPath _ _

/-- FSUB writes the single or double result with a clear upper half at FPCR zero and leaves FPSR open. -/
theorem fsub_program (w : FpWidth) (d n m : BitVec 5) :
    Fsub.exec.total.prog Rat ⟨w.code,m,n,d⟩ =
      calculation w.fmt d.toFin n.toFin (binaryOperands w.fmt n.toFin m.toFin)
        (fun a c => fpSub (real := Rat) w.fmt a.1 a.2 c true) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      ∃ t : State, (Fsub.exec.total.prog Rat ⟨w.code,m,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (match w with
          | .d => (doubleSub (readV n.toFin 64 s.regs) (readV m.toFin 64 s.regs)).zeroExtend 128
          | .s => (floatSub (readV n.toFin 32 s.regs) (readV m.toFin 32 s.regs)).zeroExtend 128) ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have step : Fsub.exec.total.prog Rat ⟨w.code,m,n,d⟩ =
      calculation w.fmt d.toFin n.toFin (binaryOperands w.fmt n.toFin m.toFin)
        (fun a c => fpSub (real := Rat) w.fmt a.1 a.2 c true) := by
    simp only [LawfulStep.LawfulExecSpec.total, IsaWitness.Forms.Impl.Case.ofLawful_prog]
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl
  rw [step]
  cases w
  · simp only [FpWidth.fmt]
    refine calculateWrite _ _ _ _ _ s access ctrl _ ?_
    exact doubleSub_everyPath _ _
  · simp only [FpWidth.fmt]
    refine calculateWrite _ _ _ _ _ s access ctrl _ ?_
    exact floatSub_everyPath _ _

/-- FMUL writes the single or double result with a clear upper half at FPCR zero and leaves FPSR open. -/
theorem fmul_program (w : FpWidth) (d n m : BitVec 5) :
    Fmul.exec.total.prog Rat ⟨w.code,m,n,d⟩ =
      calculation w.fmt d.toFin n.toFin (binaryOperands w.fmt n.toFin m.toFin)
        (fun a c => fpMul (real := Rat) w.fmt a.1 a.2 c) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      ∃ t : State, (Fmul.exec.total.prog Rat ⟨w.code,m,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (match w with
          | .d => (doubleMul (readV n.toFin 64 s.regs) (readV m.toFin 64 s.regs)).zeroExtend 128
          | .s => (floatMul (readV n.toFin 32 s.regs) (readV m.toFin 32 s.regs)).zeroExtend 128) ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have step : Fmul.exec.total.prog Rat ⟨w.code,m,n,d⟩ =
      calculation w.fmt d.toFin n.toFin (binaryOperands w.fmt n.toFin m.toFin)
        (fun a c => fpMul (real := Rat) w.fmt a.1 a.2 c) := by
    simp only [LawfulStep.LawfulExecSpec.total, IsaWitness.Forms.Impl.Case.ofLawful_prog]
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl
  rw [step]
  cases w
  · simp only [FpWidth.fmt]
    refine calculateWrite _ _ _ _ _ s access ctrl _ ?_
    exact doubleMul_everyPath _ _
  · simp only [FpWidth.fmt]
    refine calculateWrite _ _ _ _ _ s access ctrl _ ?_
    exact floatMul_everyPath _ _

/-- FDIV writes the single or double result with a clear upper half at FPCR zero and leaves FPSR open. -/
theorem fdiv_program (w : FpWidth) (d n m : BitVec 5) :
    Fdiv.exec.total.prog Rat ⟨w.code,m,n,d⟩ =
      calculation w.fmt d.toFin n.toFin (binaryOperands w.fmt n.toFin m.toFin)
        (fun a c => fpDiv (real := Rat) w.fmt a.1 a.2 c) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      ∃ t : State, (Fdiv.exec.total.prog Rat ⟨w.code,m,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (match w with
          | .d => (doubleDiv (readV n.toFin 64 s.regs) (readV m.toFin 64 s.regs)).zeroExtend 128
          | .s => (floatDiv (readV n.toFin 32 s.regs) (readV m.toFin 32 s.regs)).zeroExtend 128) ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have step : Fdiv.exec.total.prog Rat ⟨w.code,m,n,d⟩ =
      calculation w.fmt d.toFin n.toFin (binaryOperands w.fmt n.toFin m.toFin)
        (fun a c => fpDiv (real := Rat) w.fmt a.1 a.2 c) := by
    simp only [LawfulStep.LawfulExecSpec.total, IsaWitness.Forms.Impl.Case.ofLawful_prog]
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl
  rw [step]
  cases w
  · simp only [FpWidth.fmt]
    refine calculateWrite _ _ _ _ _ s access ctrl _ ?_
    exact doubleDiv_everyPath _ _
  · simp only [FpWidth.fmt]
    refine calculateWrite _ _ _ _ _ s access ctrl _ ?_
    exact floatDiv_everyPath _ _

/-- FCVT from single to double clears the upper half at FPCR zero and leaves FPSR open. -/
theorem fcvt_single_to_double_program (bti : Bool) (x : Fcvt.Fields)
    (formats : Fcvt.formats x = some (.single, .double)) :
    Fcvt.body Rat bti x =
      eodW bti (IsaWitness.Forms.Impl.Forms.ScalarFP.Precision.program (real := Rat) .single .double x.rd.toFin x.rn.toFin) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault s = false) →
      ∃ t : State, (Fcvt.body Rat bti x).run s = .ok () t ∧
        (t.regs._Z[x.rd.toFin]).extractLsb' 0 128 = (floatToDouble (readV x.rn.toFin 32 s.regs)).zeroExtend 128 ∧
        ((t.regs._Z[x.rd.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have step : Fcvt.body Rat bti x =
      eodW bti (IsaWitness.Forms.Impl.Forms.ScalarFP.Precision.program (real := Rat) .single .double x.rd.toFin x.rn.toFin) := by
    simp only [Fcvt.body, IsaWitness.Forms.Impl.Case.ofLawful_prog, Fcvt.tail, formats] <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl safe
  rw [step]
  have pass (p : Prog) : (eodW bti p).run s = p.run s := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  unfold IsaWitness.Forms.Impl.Forms.ScalarFP.Precision.program
  refine calculateWrite _ _ _ _ _ s access ctrl _ ?_
  exact floatToDouble_everyPath _

/-- FCVT from double to single clears the upper half at FPCR zero and leaves FPSR open. -/
theorem fcvt_double_to_single_program (bti : Bool) (x : Fcvt.Fields)
    (formats : Fcvt.formats x = some (.double, .single)) :
    Fcvt.body Rat bti x =
      eodW bti (IsaWitness.Forms.Impl.Forms.ScalarFP.Precision.program (real := Rat) .double .single x.rd.toFin x.rn.toFin) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault s = false) →
      ∃ t : State, (Fcvt.body Rat bti x).run s = .ok () t ∧
        (t.regs._Z[x.rd.toFin]).extractLsb' 0 128 = (doubleToFloat (readV x.rn.toFin 64 s.regs)).zeroExtend 128 ∧
        ((t.regs._Z[x.rd.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have step : Fcvt.body Rat bti x =
      eodW bti (IsaWitness.Forms.Impl.Forms.ScalarFP.Precision.program (real := Rat) .double .single x.rd.toFin x.rn.toFin) := by
    simp only [Fcvt.body, IsaWitness.Forms.Impl.Case.ofLawful_prog, Fcvt.tail, formats] <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl safe
  rw [step]
  have pass (p : Prog) : (eodW bti p).run s = p.run s := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  unfold IsaWitness.Forms.Impl.Forms.ScalarFP.Precision.program
  refine calculateWrite _ _ _ _ _ s access ctrl _ ?_
  exact doubleToFloat_everyPath _

/-- Immediate FMOV writes the expanded constant and clears the upper half for any FPCR, leaving FPSR open. -/
theorem fmov_constant_program (w : FpWidth) (bti : Bool) (d : BitVec 5) (imm : BitVec 8) :
    FmovImm.body bti ⟨w.code,imm,d⟩ =
      eodW bti (IsaWitness.Forms.Impl.SimdAccess.checkFpen
        (writeV d.toFin (fun _ => Move.expand w.fmt imm))) ∧
    ∀ s : State, FPAccess s.regs →
      (bti = true → btiFault s = false) →
      ∃ t : State, (FmovImm.body bti ⟨w.code,imm,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (Move.expand w.fmt imm).zeroExtend 128 ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have step : FmovImm.body bti ⟨w.code,imm,d⟩ =
      eodW bti (IsaWitness.Forms.Impl.SimdAccess.checkFpen
        (writeV d.toFin (fun _ => Move.expand w.fmt imm))) := by
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access safe
  rw [step]
  have pass (p : Prog) : (eodW bti p).run s = p.run s := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  apply enabled s access
  intro u regs
  rw [_root_.IsaWitness.Release.Export.TwoRunSimdSteps.writeRun]
  refine ⟨_, rfl, ?_⟩
  rw [_root_.IsaWitness.Release.Export.TwoRunSimdSteps.lanes, if_pos rfl]
  exact ⟨rfl, TwoRunVectorLane.narrow_high _ (by cases w <;> decide)⟩

/-- FCSEL writes the operand selected by the flags and clears the upper half for any FPCR, leaving FPSR open. -/
theorem fcsel_program (w : FpWidth) (bti : Bool) (d n m : BitVec 5) (cond : BitVec 4) :
    Fcsel.body bti ⟨w.code,m,cond,n,d⟩ =
      eodW bti (IsaWitness.Forms.Impl.SimdAccess.checkFpen
        (IsaWitness.Forms.Impl.BtiStep.bumps [669] (writeV d.toFin (fun r => if IsaWitness.Forms.Impl.Forms.Conditional.holds cond r.PSTATE then
          readV n.toFin w.fmt.bits r else readV m.toFin w.fmt.bits r)))) ∧
    ∀ s : State, FPAccess s.regs →
      (bti = true → btiFault s = false) →
      ∃ t : State, (Fcsel.body bti ⟨w.code,m,cond,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (if IsaWitness.Forms.Impl.Forms.Conditional.holds cond s.regs.PSTATE then
          readV n.toFin w.fmt.bits s.regs else readV m.toFin w.fmt.bits s.regs).zeroExtend 128 ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have step : Fcsel.body bti ⟨w.code,m,cond,n,d⟩ =
      eodW bti (IsaWitness.Forms.Impl.SimdAccess.checkFpen
        (IsaWitness.Forms.Impl.BtiStep.bumps [669] (writeV d.toFin (fun r => if IsaWitness.Forms.Impl.Forms.Conditional.holds cond r.PSTATE then
          readV n.toFin w.fmt.bits r else readV m.toFin w.fmt.bits r)))) := by
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access safe
  rw [step]
  have pass (p : Prog) : (eodW bti p).run s = p.run s := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  apply enabled s access
  intro u regs
  rw [runSites]
  rw [_root_.IsaWitness.Release.Export.TwoRunSimdSteps.writeRun, IsaWitness.Std.BtiStep.bumpsState_regs, regs]
  refine ⟨_, rfl, ?_⟩
  rw [_root_.IsaWitness.Release.Export.TwoRunSimdSteps.lanes, if_pos rfl]
  exact ⟨rfl, TwoRunVectorLane.narrow_high _ (by cases w <;> decide)⟩

end IsaWitness.Release.Export.TwoRunFpScalar
end
