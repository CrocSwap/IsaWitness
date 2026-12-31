/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunFpFused
public import IsaWitness.Release.Export.FpValueSingleMulAdd

/-! Single-precision writes for the four fused programs, with checks and operand order explicit.
The value theorems speak only of the result named.
That everything else but FPSR stays as it was is not said here. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunFpFusedSingle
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

private theorem signStep (flip : Bool) (x : BitVec 32) (k : BitVec 32 → Prog)
    (s : State) (ctrl : fpcrAt s.regs = 0#64) :
    ∃ t : State, fpcrAt t.regs = 0#64 ∧
      (negateProg (real := Rat) .single flip x k).run s =
        (k (if flip then floatNeg x else x)).run t := by
  cases flip with
  | false => exact ⟨s, ctrl, rfl⟩
  | true =>
    simp only [negateProg, ↓reduceIte, IsaWitness.Std.Prog.run_peek, ctrl]
    obtain ⟨v, t, hv, same, eq⟩ := lower_run _ k _ (floatNeg_everyPath x) s
    subst v
    refine ⟨t, ?_, eq⟩
    obtain ⟨f, ht⟩ := same.regs
    rw [ht]
    exact ctrl

private theorem fusedWrite (negN negA : Bool) (d n m a : Fin 32) (s : State)
    (access : FPAccess s.regs) (ctrl : s.regs.FPCR = 0#64) :
    let av := readV a 32 s.regs
    let nv := readV n 32 s.regs
    let mv := readV m 32 s.regs
    ∃ t : State, (fusedProgram (real := Rat) .single negN negA d n m a).run s = .ok () t ∧
        (t.regs._Z[d]).extractLsb' 0 128 = (floatMulAdd
          (if negA then floatNeg av else av) (if negN then floatNeg nv else nv) mv).zeroExtend 128 ∧
        ((t.regs._Z[d]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  dsimp only
  unfold fusedProgram
  apply bodyWrite _ _ _ s access ctrl
  intro u zero
  let av := readV a 32 s.regs
  let nv := readV n 32 s.regs
  let mv := readV m 32 s.regs
  let cont := fun x y : BitVec 32 =>
    (fpMulAdd (real := Rat) .single x y mv 0#64 true).lower (finish .single d 0)
  let contA := fun x => negateProg (real := Rat) .single negN nv (cont x)
  change ∃ t : State, (negateProg (real := Rat) .single negA av contA).run u = .ok () t ∧ _
  obtain ⟨u₁, h₁, e₁⟩ := signStep negA av contA u zero
  let a' := if negA then floatNeg av else av
  let n' := if negN then floatNeg nv else nv
  obtain ⟨u₂, _, e₂⟩ := signStep negN nv (cont a') u₁ h₁
  obtain ⟨v, t, hv, _, e₃⟩ := lower_run _ (finish .single d 0) _ (floatMulAdd_everyPath a' n' mv) u₂
  subst v
  have eq := e₁.trans (e₂.trans e₃)
  rw [eq]
  exact finishWrite .single d _ t

private theorem pass (bti : Bool) (p : Prog) (s : State)
    (safe : bti = true → btiFault s = false) : (eodW bti p).run s = p.run s := by
  cases bti with
  | false => rfl
  | true => exact eodRun true p _ (safe rfl)

/-- FMADD writes the fused single result with a clear upper half at FPCR zero and leaves FPSR open. -/
theorem fmadd_single_value (d n m a : BitVec 5)
    (s : State) (access : FPAccess s.regs) (ctrl : s.regs.FPCR = 0#64) :
    ∃ t : State, (Fmadd.exec.total.prog Rat ⟨FpWidth.s.code,m,a,n,d⟩).run s = .ok () t ∧
      (t.regs._Z[d.toFin]).extractLsb' 0 128 = (floatFMADD (readV a.toFin 32 s.regs)
        (readV n.toFin 32 s.regs) (readV m.toFin 32 s.regs)).zeroExtend 128 ∧
      ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  rw [(TwoRunFpFused.fmadd_program .s d n m a).1]
  refine calculateWrite _ _ _ _ _ s access ctrl _ ?_
  exact floatMulAdd_everyPath _ _ _

/-- FMSUB writes the fused single result with a clear upper half at FPCR zero and leaves FPSR open. -/
theorem fmsub_single_value (bti : Bool) (d n m a : BitVec 5)
    (s : State) (access : FPAccess s.regs) (ctrl : s.regs.FPCR = 0#64)
    (safe : bti = true → btiFault s = false) :
    ∃ t : State, (Fmsub.body Rat bti ⟨FpWidth.s.code,m,a,n,d⟩).run s = .ok () t ∧
      (t.regs._Z[d.toFin]).extractLsb' 0 128 = (floatFMSUB (readV a.toFin 32 s.regs)
        (readV n.toFin 32 s.regs) (readV m.toFin 32 s.regs)).zeroExtend 128 ∧
      ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  rw [(TwoRunFpFused.fmsub_program .s bti d n m a).1, pass bti _ s safe]
  exact fusedWrite true false d.toFin n.toFin m.toFin a.toFin s access ctrl

/-- FNMADD writes the fused single result with a clear upper half at FPCR zero and leaves FPSR open. -/
theorem fnmadd_single_value (bti : Bool) (d n m a : BitVec 5)
    (s : State) (access : FPAccess s.regs) (ctrl : s.regs.FPCR = 0#64)
    (safe : bti = true → btiFault s = false) :
    ∃ t : State, (Fnmadd.body Rat bti ⟨FpWidth.s.code,m,a,n,d⟩).run s = .ok () t ∧
      (t.regs._Z[d.toFin]).extractLsb' 0 128 = (floatFNMADD (readV a.toFin 32 s.regs)
        (readV n.toFin 32 s.regs) (readV m.toFin 32 s.regs)).zeroExtend 128 ∧
      ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  rw [(TwoRunFpFused.fnmadd_program .s bti d n m a).1, pass bti _ s safe]
  exact fusedWrite true true d.toFin n.toFin m.toFin a.toFin s access ctrl

/-- FNMSUB writes the fused single result with a clear upper half at FPCR zero and leaves FPSR open. -/
theorem fnmsub_single_value (bti : Bool) (d n m a : BitVec 5)
    (s : State) (access : FPAccess s.regs) (ctrl : s.regs.FPCR = 0#64)
    (safe : bti = true → btiFault s = false) :
    ∃ t : State, (Fnmsub.body Rat bti ⟨FpWidth.s.code,m,a,n,d⟩).run s = .ok () t ∧
      (t.regs._Z[d.toFin]).extractLsb' 0 128 = (floatFNMSUB (readV a.toFin 32 s.regs)
        (readV n.toFin 32 s.regs) (readV m.toFin 32 s.regs)).zeroExtend 128 ∧
      ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  rw [(TwoRunFpFused.fnmsub_program .s bti d n m a).1, pass bti _ s safe]
  exact fusedWrite false true d.toFin n.toFin m.toFin a.toFin s access ctrl

end IsaWitness.Release.Export.TwoRunFpFusedSingle
end
