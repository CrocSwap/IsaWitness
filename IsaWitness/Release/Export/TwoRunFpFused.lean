/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunFpValueGeneral
public import IsaWitness.Release.Export.TwoRunFmov
public import IsaWitness.Release.Export.TwoRunVectorLane
public import IsaWitness.Release.Export.FpValueSingleProduct
public import IsaWitness.Release.Export.FpValueUnary
public import IsaWitness.Release.Export.FpValueSingleUnary
public import IsaWitness.Release.Export.FpValueMulAdd
public import IsaWitness.Forms.Export.InstructionFacts.ScalarFP.Data6

/-! FNMUL negates after multiplication, while fused instructions change operand signs before the one rounding.
The value theorems speak only of the result named.
That everything else but FPSR stays as it was is not said here. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunFpFused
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

open NegatedArithmetic

private theorem bodyWrite {α : Type} (src : Fin 32) (args : ArmFull.Regs → α)
    (core : α → BitVec 64 → BitVec 128 → Prog) (s : State) (access : FPAccess s.regs)
    (ctrl : s.regs.FPCR = 0#64) (Q : State → Prop)
    (ok : ∀ u : State, fpcrAt u.regs = 0#64 →
      ∃ t : State, (core (args s.regs) 0#64 0#128).run u = .ok () t ∧ Q t) :
    ∃ t : State, (bodyProg src args core).run s = .ok () t ∧ Q t := by
  unfold bodyProg
  apply enabled s access
  intro u regs
  have zero : fpcrAt s.regs = 0#64 := by simp [fpcrAt, ctrl]
  rw [IsaWitness.Std.Prog.run_peek, IsaWitness.Std.Prog.run_peek, regs, zero]
  let k := fun merge : Bool =>
    if merge then Prog.peek (readV src 128) (core (args s.regs) 0#64)
    else core (args s.regs) 0#64 0#128
  obtain ⟨w, same, run⟩ := merging 0#64 rfl k u
  change ∃ t : State, (askMerging (fun _ => 0#64) k).run u = .ok () t ∧ _
  rw [run]
  apply ok
  obtain ⟨f, hw⟩ := same.regs
  rw [hw]
  change fpcrAt u.regs = _
  rw [regs, zero]

private theorem signStep (flip : Bool) (x : BitVec 64) (k : BitVec 64 → Prog)
    (s : State) (ctrl : fpcrAt s.regs = 0#64) :
    ∃ t : State, fpcrAt t.regs = 0#64 ∧
      (negateProg (real := Rat) .double flip x k).run s =
        (k (if flip then doubleNeg x else x)).run t := by
  cases flip with
  | false => exact ⟨s, ctrl, rfl⟩
  | true =>
    simp only [negateProg, ↓reduceIte, IsaWitness.Std.Prog.run_peek, ctrl]
    obtain ⟨v, t, hv, same, eq⟩ := lower_run _ k _ (doubleNeg_everyPath x) s
    subst v
    refine ⟨t, ?_, eq⟩
    obtain ⟨f, ht⟩ := same.regs
    rw [ht]
    exact ctrl

private theorem fusedWrite (negN negA : Bool) (d n m a : Fin 32) (s : State)
    (access : FPAccess s.regs) (ctrl : s.regs.FPCR = 0#64) :
    let av := readV a 64 s.regs
    let nv := readV n 64 s.regs
    let mv := readV m 64 s.regs
    ∃ t : State, (fusedProgram (real := Rat) .double negN negA d n m a).run s = .ok () t ∧
        (t.regs._Z[d]).extractLsb' 0 128 = (doubleMulAdd
          (if negA then doubleNeg av else av) (if negN then doubleNeg nv else nv) mv).zeroExtend 128 ∧
        ((t.regs._Z[d]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  dsimp only
  unfold fusedProgram
  apply bodyWrite _ _ _ s access ctrl
  intro u zero
  let av := readV a 64 s.regs
  let nv := readV n 64 s.regs
  let mv := readV m 64 s.regs
  let cont := fun x y : BitVec 64 =>
    (fpMulAdd (real := Rat) .double x y mv 0#64 true).lower (finish .double d 0)
  let contA := fun x => negateProg (real := Rat) .double negN nv (cont x)
  change ∃ t : State, (negateProg (real := Rat) .double negA av contA).run u = .ok () t ∧ _
  obtain ⟨u₁, h₁, e₁⟩ := signStep negA av contA u zero
  let a' := if negA then doubleNeg av else av
  let n' := if negN then doubleNeg nv else nv
  obtain ⟨u₂, _, e₂⟩ := signStep negN nv (cont a') u₁ h₁
  obtain ⟨v, t, hv, _, e₃⟩ := lower_run _ (finish .double d 0) _ (doubleMulAdd_everyPath a' n' mv) u₂
  subst v
  have eq := e₁.trans (e₂.trans e₃)
  rw [eq]
  exact finishWrite .double d _ t

private theorem negProduct (fmt : Format) (d : Fin 32) (n m p v : BitVec fmt.bits)
    (mul : EveryPath (fpMul (real := Rat) fmt n m 0#64) (· = p))
    (flip : EveryPath (Sign.value Rat true fmt p 0#64) (· = v))
    (u : State) (ctrl : fpcrAt u.regs = 0#64) :
    ∃ t : State, (mulProgCore (real := Rat) fmt d n m 0#64 0#128).run u = .ok () t ∧
        (t.regs._Z[d]).extractLsb' 0 128 = v.zeroExtend 128 ∧
        ((t.regs._Z[d]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  let k := fun x => negateProg (real := Rat) fmt true x (finish fmt d 0)
  obtain ⟨y, t, hy, same, run⟩ := lower_run _ k _ mul u
  subst y
  have zero : fpcrAt t.regs = 0#64 := by
    obtain ⟨f, ht⟩ := same.regs
    rw [ht]
    exact ctrl
  change ∃ t : State, ((fpMul (real := Rat) fmt n m 0#64).lower k).run u = .ok () t ∧ _
  rw [run]
  simp only [k, negateProg, ↓reduceIte, IsaWitness.Std.Prog.run_peek, zero]
  obtain ⟨z, w, hz, _, eq⟩ := lower_run _ (finish fmt d 0) _ flip t
  subst z
  rw [eq]
  exact finishWrite fmt d v w

/-- FNMUL negates the rounded single or double product at FPCR zero, clears the upper half and leaves FPSR open. -/
theorem fnmul_program (w : FpWidth) (bti : Bool) (d n m : BitVec 5) :
    Fnmul.body Rat bti ⟨w.code,m,n,d⟩ =
      eodW bti (mulProgram (real := Rat) w.fmt d.toFin n.toFin m.toFin) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault s = false) →
      ∃ t : State, (Fnmul.body Rat bti ⟨w.code,m,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (match w with
          | .d => (doubleNeg (doubleMul (readV n.toFin 64 s.regs) (readV m.toFin 64 s.regs))).zeroExtend 128
          | .s => (floatNeg (floatMul (readV n.toFin 32 s.regs) (readV m.toFin 32 s.regs))).zeroExtend 128) ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have step : Fnmul.body Rat bti ⟨w.code,m,n,d⟩ =
      eodW bti (mulProgram (real := Rat) w.fmt d.toFin n.toFin m.toFin) := by
    simp only [Fnmul.body, IsaWitness.Forms.Impl.Case.ofLawful_prog]
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl safe
  rw [step]
  have pass (p : Prog) : (eodW bti p).run s = p.run s := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  unfold mulProgram
  apply bodyWrite _ _ _ s access ctrl
  intro u zero
  cases w
  · exact negProduct .double d.toFin _ _ _ _ (doubleMul_everyPath
      (readV n.toFin 64 s.regs) (readV m.toFin 64 s.regs)) (doubleNeg_everyPath _) u zero
  · exact negProduct .single d.toFin _ _ _ _ (floatMul_everyPath
      (readV n.toFin 32 s.regs) (readV m.toFin 32 s.regs)) (floatNeg_everyPath _) u zero

/-- FMADD has both scalar programs and writes the fused double result with a clear upper half at FPCR zero, leaving FPSR open. -/
theorem fmadd_program (w : FpWidth) (d n m a : BitVec 5) :
    Fmadd.exec.total.prog Rat ⟨w.code,m,a,n,d⟩ =
      calculation w.fmt d.toFin a.toFin (fusedOperands w.fmt a.toFin n.toFin m.toFin)
        (fun x c => fpMulAdd (real := Rat) w.fmt x.1 x.2.1 x.2.2 c true) ∧
    (w = .d → ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      ∃ t : State, (Fmadd.exec.total.prog Rat ⟨w.code,m,a,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (doubleFMADD (readV a.toFin 64 s.regs)
          (readV n.toFin 64 s.regs) (readV m.toFin 64 s.regs)).zeroExtend 128 ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0) := by
  have step : Fmadd.exec.total.prog Rat ⟨w.code,m,a,n,d⟩ =
      calculation w.fmt d.toFin a.toFin (fusedOperands w.fmt a.toFin n.toFin m.toFin)
        (fun x c => fpMulAdd (real := Rat) w.fmt x.1 x.2.1 x.2.2 c true) := by
    simp only [LawfulStep.LawfulExecSpec.total, IsaWitness.Forms.Impl.Case.ofLawful_prog]
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro hd
  subst w
  intro s access ctrl
  rw [step]
  refine calculateWrite _ _ _ _ _ s access ctrl _ ?_
  exact doubleMulAdd_everyPath _ _ _

/-- FMSUB has both scalar programs and writes the fused double result with a clear upper half at FPCR zero, leaving FPSR open. -/
theorem fmsub_program (w : FpWidth) (bti : Bool) (d n m a : BitVec 5) :
    Fmsub.body Rat bti ⟨w.code,m,a,n,d⟩ =
      eodW bti (fusedProgram (real := Rat) w.fmt true false d.toFin n.toFin m.toFin a.toFin) ∧
    (w = .d → ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault s = false) →
      ∃ t : State, (Fmsub.body Rat bti ⟨w.code,m,a,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (doubleFMSUB (readV a.toFin 64 s.regs)
          (readV n.toFin 64 s.regs) (readV m.toFin 64 s.regs)).zeroExtend 128 ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0) := by
  have step : Fmsub.body Rat bti ⟨w.code,m,a,n,d⟩ =
      eodW bti (fusedProgram (real := Rat) w.fmt true false d.toFin n.toFin m.toFin a.toFin) := by
    simp only [Fmsub.body, IsaWitness.Forms.Impl.Case.ofLawful_prog]
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro hd
  subst w
  intro s access ctrl safe
  rw [step]
  have pass (p : Prog) : (eodW bti p).run s = p.run s := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  exact fusedWrite true false d.toFin n.toFin m.toFin a.toFin s access ctrl

/-- FNMADD has both scalar programs and writes the fused double result with a clear upper half at FPCR zero, leaving FPSR open. -/
theorem fnmadd_program (w : FpWidth) (bti : Bool) (d n m a : BitVec 5) :
    Fnmadd.body Rat bti ⟨w.code,m,a,n,d⟩ =
      eodW bti (fusedProgram (real := Rat) w.fmt true true d.toFin n.toFin m.toFin a.toFin) ∧
    (w = .d → ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault s = false) →
      ∃ t : State, (Fnmadd.body Rat bti ⟨w.code,m,a,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (doubleFNMADD (readV a.toFin 64 s.regs)
          (readV n.toFin 64 s.regs) (readV m.toFin 64 s.regs)).zeroExtend 128 ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0) := by
  have step : Fnmadd.body Rat bti ⟨w.code,m,a,n,d⟩ =
      eodW bti (fusedProgram (real := Rat) w.fmt true true d.toFin n.toFin m.toFin a.toFin) := by
    simp only [Fnmadd.body, IsaWitness.Forms.Impl.Case.ofLawful_prog]
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro hd
  subst w
  intro s access ctrl safe
  rw [step]
  have pass (p : Prog) : (eodW bti p).run s = p.run s := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  exact fusedWrite true true d.toFin n.toFin m.toFin a.toFin s access ctrl

/-- FNMSUB has both scalar programs and writes the fused double result with a clear upper half at FPCR zero, leaving FPSR open. -/
theorem fnmsub_program (w : FpWidth) (bti : Bool) (d n m a : BitVec 5) :
    Fnmsub.body Rat bti ⟨w.code,m,a,n,d⟩ =
      eodW bti (fusedProgram (real := Rat) w.fmt false true d.toFin n.toFin m.toFin a.toFin) ∧
    (w = .d → ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault s = false) →
      ∃ t : State, (Fnmsub.body Rat bti ⟨w.code,m,a,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (doubleFNMSUB (readV a.toFin 64 s.regs)
          (readV n.toFin 64 s.regs) (readV m.toFin 64 s.regs)).zeroExtend 128 ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0) := by
  have step : Fnmsub.body Rat bti ⟨w.code,m,a,n,d⟩ =
      eodW bti (fusedProgram (real := Rat) w.fmt false true d.toFin n.toFin m.toFin a.toFin) := by
    simp only [Fnmsub.body, IsaWitness.Forms.Impl.Case.ofLawful_prog]
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro hd
  subst w
  intro s access ctrl safe
  rw [step]
  have pass (p : Prog) : (eodW bti p).run s = p.run s := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  exact fusedWrite false true d.toFin n.toFin m.toFin a.toFin s access ctrl

end IsaWitness.Release.Export.TwoRunFpFused
end
