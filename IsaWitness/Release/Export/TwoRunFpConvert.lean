/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunFpValueGeneral
public import IsaWitness.Release.Export.TwoRunFmov
public import IsaWitness.Release.Export.TwoRunVectorLane
public import IsaWitness.Release.Export.FpValueCompare
public import IsaWitness.Release.Export.FpValueSingleCompare
public import IsaWitness.Release.Export.FpValueUnary
public import IsaWitness.Release.Export.FpValueSingleUnary
public import IsaWitness.Release.Export.FpValueToInteger
public import IsaWitness.Release.Export.FpValueSingleToInteger
public import IsaWitness.Forms.Export.InstructionFacts.ScalarFP.Data6

/-! Scalar comparisons and unscaled transfers between floating-point and integer formats.
The value theorems speak only of the result named.
That everything else but FPSR stays as it was is not said here. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunFpConvert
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

private theorem scalarWrite (fmt : Format) (d : Fin 32) (v : BitVec fmt.bits) (s : State) :
    ∃ t : State, (writeV d (fun _ => v)).run s = .ok () t ∧
        (t.regs._Z[d]).extractLsb' 0 128 = v.zeroExtend 128 ∧
        ((t.regs._Z[d]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  refine ⟨_, _root_.IsaWitness.Release.Export.TwoRunSimdSteps.writeRun d (fun _ => v) s, ?_⟩
  rw [_root_.IsaWitness.Release.Export.TwoRunSimdSteps.lanes, if_pos rfl]
  exact ⟨rfl, TwoRunVectorLane.narrow_high v (by cases fmt <;> decide)⟩

private theorem compareWrite (fmt : Format) (n m : Fin 32) (z signal : Bool)
    (s : State) (access : FPAccess s.regs) (ctrl : s.regs.FPCR = 0#64)
    (flags : BitVec 4) (path : EveryPath (Compare.value (real := Rat) fmt
      (readV n fmt.bits s.regs) (Compare.operand fmt m z s.regs) signal 0#64) (· = flags)) :
    ∃ t : State, (Compare.program (real := Rat) (.uncond z) fmt n m signal).run s = .ok () t ∧
      t.regs.PSTATE = (IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV flags s.regs).PSTATE := by
  unfold Compare.program
  apply enabled s access
  intro u regs
  have zero : fpcrAt s.regs = 0#64 := by simp [fpcrAt, ctrl]
  simp only [Compare.calculate, IsaWitness.Std.Prog.run_peek, regs, zero]
  obtain ⟨y, t, hy, same, run⟩ := lower_run _ (Compare.finish none) _ path u
  subst y
  rw [run]
  change ∃ v : State, (Prog.setRegs (fun _ => IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV flags)
    [Loc.nzcv] Prog.done).run t = .ok () v ∧ _
  rw [IsaWitness.Std.Prog.run_setRegs, IsaWitness.Std.Prog.run_done]
  refine ⟨_, rfl, ?_⟩
  obtain ⟨f, ht⟩ := same.regs
  change (IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV flags t.regs).PSTATE = _
  rw [ht, regs] <;> rfl

/-- FCMP sets NZCV from a register or zero comparison at FPCR zero and leaves FPSR open. -/
theorem fcmp_program (w : FpWidth) (bti : Bool) (n m : BitVec 5) (z : BitVec 1) :
    Fcmp.body Rat bti ⟨w.code,m,n,z⟩ =
      eodW bti (Compare.program (real := Rat) (.uncond (z == 1#1)) w.fmt n.toFin m.toFin false) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault s = false) →
      ∃ t : State, (Fcmp.body Rat bti ⟨w.code,m,n,z⟩).run s = .ok () t ∧
        t.regs.PSTATE = (IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV
          (match w with
          | .d => compareFlags (readV n.toFin 64 s.regs)
             (Compare.operand .double m.toFin (z == 1#1) s.regs)
          | .s => floatCompareFlags (readV n.toFin 32 s.regs)
             (Compare.operand .single m.toFin (z == 1#1) s.regs)) s.regs).PSTATE := by
  have step : Fcmp.body Rat bti ⟨w.code,m,n,z⟩ =
      eodW bti (Compare.program (real := Rat) (.uncond (z == 1#1)) w.fmt n.toFin m.toFin false) := by
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl safe
  rw [step]
  have pass (p : Prog) : (eodW bti p).run s = p.run s := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  cases w
  · refine compareWrite _ _ _ _ _ s access ctrl _ ?_
    exact compare_everyPath _ _ _
  · refine compareWrite _ _ _ _ _ s access ctrl _ ?_
    exact floatCompare_everyPath _ _ _

/-- FCMPE sets NZCV from a register or zero comparison at FPCR zero and leaves FPSR open. -/
theorem fcmpe_program (w : FpWidth) (bti : Bool) (n m : BitVec 5) (z : BitVec 1) :
    Fcmpe.body Rat bti ⟨w.code,m,n,z⟩ =
      eodW bti (Compare.program (real := Rat) (.uncond (z == 1#1)) w.fmt n.toFin m.toFin true) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault s = false) →
      ∃ t : State, (Fcmpe.body Rat bti ⟨w.code,m,n,z⟩).run s = .ok () t ∧
        t.regs.PSTATE = (IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV
          (match w with
          | .d => compareFlags (readV n.toFin 64 s.regs)
             (Compare.operand .double m.toFin (z == 1#1) s.regs)
          | .s => floatCompareFlags (readV n.toFin 32 s.regs)
             (Compare.operand .single m.toFin (z == 1#1) s.regs)) s.regs).PSTATE := by
  have step : Fcmpe.body Rat bti ⟨w.code,m,n,z⟩ =
      eodW bti (Compare.program (real := Rat) (.uncond (z == 1#1)) w.fmt n.toFin m.toFin true) := by
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl safe
  rw [step]
  have pass (p : Prog) : (eodW bti p).run s = p.run s := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  cases w
  · refine compareWrite _ _ _ _ _ s access ctrl _ ?_
    exact compare_everyPath _ _ _
  · refine compareWrite _ _ _ _ _ s access ctrl _ ?_
    exact floatCompare_everyPath _ _ _

private theorem convertWrite (fmt : Format) (size : Convert.IntSize) (d : Fin 32) (n : BitVec 5)
    (unsigned : Bool) (s : State) (access : FPAccess s.regs) (ctrl : s.regs.FPCR = 0#64)
    (v : BitVec fmt.bits) (path : EveryPath (Convert.integerToFloatAt (real := Rat) fmt size unsigned
      (intSrc size s.regs.gpr n) 0#64 (Convert.zeroFraction size)) (· = v)) :
    ∃ t : State, (Convert.program (real := Rat) fmt size d n unsigned).run s = .ok () t ∧
        (t.regs._Z[d]).extractLsb' 0 128 = v.zeroExtend 128 ∧
        ((t.regs._Z[d]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  unfold Convert.program Convert.programAt
  apply enabled s access
  intro u regs
  have zero : fpcrAt s.regs = 0#64 := by simp [fpcrAt, ctrl]
  rw [IsaWitness.Std.Prog.run_peek, regs, zero]
  let k := fun merge : Bool => Convert.transfer (real := Rat) fmt size d n unsigned merge 0#64 4196 4197 (Convert.zeroFraction size)
  obtain ⟨w, same, go⟩ := merging 0#64 rfl k u
  change ∃ t : State, (askMerging (fun _ => 0#64) k).run u = .ok () t ∧ _
  rw [go]
  obtain ⟨f, hw⟩ := same.regs
  let start := IsaWitness.Std.BtiStep.bumpsState [4196,4197] w

  simp only [k, Convert.transfer, runSites, IsaWitness.Std.Prog.run_peek, IsaWitness.Std.BtiStep.bumpsState_regs, hw, regs, readIntSrc, Convert.seedAt, Bool.false_eq_true, ↓reduceIte]
  change ∃ t : State, ((Convert.integerToFloatAt (real := Rat) fmt size unsigned
      (intSrc size s.regs.gpr n) 0#64 (Convert.zeroFraction size)).lower (Convert.writeback fmt d false 0)).run start = .ok () t ∧ _
  obtain ⟨y, t, hy, _, run⟩ := lower_run _ (Convert.writeback fmt d false 0) _ path start
  subst y
  rw [run, convertEnd]
  exact scalarWrite fmt d v t

/-- SCVTF writes the converted integer as a single or double with a clear upper half at FPCR zero and leaves FPSR open. -/
theorem scvtf_program (w : FpWidth) (bti : Bool) (sf : BitVec 1) (d n : BitVec 5) :
    Scvtf.body Rat bti ⟨sf,w.code,n,d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps Scvtf.sites (eodW bti
        (Convert.program (real := Rat) w.fmt (Scvtf.size ⟨sf,w.code,n,d⟩) d.toFin n false)) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault (IsaWitness.Std.BtiStep.bumpsState Scvtf.sites s) = false) →
      let sz := (if sf == 1#1 then Convert.IntSize.doubleword else Convert.IntSize.word)
      let x := intSrc sz s.regs.gpr n
      ∃ t : State, (Scvtf.body Rat bti ⟨sf,w.code,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (match w with
          | .d => (doubleOfInt x.toInt).zeroExtend 128
          | .s => (floatOfInt x.toInt).zeroExtend 128) ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have step : Scvtf.body Rat bti ⟨sf,w.code,n,d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps Scvtf.sites (eodW bti
        (Convert.program (real := Rat) w.fmt (Scvtf.size ⟨sf,w.code,n,d⟩) d.toFin n false)) := by
    simp only [Scvtf.body, IsaWitness.Forms.Impl.Case.ofLawful_prog]
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl safe
  rw [step, runSites]
  have pass (p : Prog) : (eodW bti p).run (IsaWitness.Std.BtiStep.bumpsState Scvtf.sites s) = p.run (IsaWitness.Std.BtiStep.bumpsState Scvtf.sites s) := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  have regs := IsaWitness.Std.BtiStep.bumpsState_regs Scvtf.sites s
  have acc : FPAccess (IsaWitness.Std.BtiStep.bumpsState Scvtf.sites s).regs := by rw [regs]; exact access
  have cr : (IsaWitness.Std.BtiStep.bumpsState Scvtf.sites s).regs.FPCR = 0#64 := by rw [regs]; exact ctrl
  try dsimp only
  cases w
  · refine convertWrite _ _ _ _ _ (IsaWitness.Std.BtiStep.bumpsState Scvtf.sites s) acc cr _ ?_
    simp only [regs]
    exact doubleOfInteger_everyPath _ _ _
  · refine convertWrite _ _ _ _ _ (IsaWitness.Std.BtiStep.bumpsState Scvtf.sites s) acc cr _ ?_
    simp only [regs]
    exact floatOfInteger_everyPath _ _ _

/-- UCVTF writes the converted integer as a single or double with a clear upper half at FPCR zero and leaves FPSR open. -/
theorem ucvtf_program (w : FpWidth) (bti : Bool) (sf : BitVec 1) (d n : BitVec 5) :
    Ucvtf.body Rat bti ⟨sf,w.code,n,d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps Ucvtf.sites (eodW bti
        (Convert.program (real := Rat) w.fmt (Ucvtf.size ⟨sf,w.code,n,d⟩) d.toFin n true)) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault (IsaWitness.Std.BtiStep.bumpsState Ucvtf.sites s) = false) →
      let sz := (if sf == 1#1 then Convert.IntSize.doubleword else Convert.IntSize.word)
      let x := intSrc sz s.regs.gpr n
      ∃ t : State, (Ucvtf.body Rat bti ⟨sf,w.code,n,d⟩).run s = .ok () t ∧
        (t.regs._Z[d.toFin]).extractLsb' 0 128 = (match w with
          | .d => (doubleOfInt (x.toNat : Int)).zeroExtend 128
          | .s => (floatOfInt (x.toNat : Int)).zeroExtend 128) ∧
        ((t.regs._Z[d.toFin]).extractLsb' 0 128).extractLsb' 64 64 = 0 := by
  have step : Ucvtf.body Rat bti ⟨sf,w.code,n,d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps Ucvtf.sites (eodW bti
        (Convert.program (real := Rat) w.fmt (Ucvtf.size ⟨sf,w.code,n,d⟩) d.toFin n true)) := by
    simp only [Ucvtf.body, IsaWitness.Forms.Impl.Case.ofLawful_prog]
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl safe
  rw [step, runSites]
  have pass (p : Prog) : (eodW bti p).run (IsaWitness.Std.BtiStep.bumpsState Ucvtf.sites s) = p.run (IsaWitness.Std.BtiStep.bumpsState Ucvtf.sites s) := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  have regs := IsaWitness.Std.BtiStep.bumpsState_regs Ucvtf.sites s
  have acc : FPAccess (IsaWitness.Std.BtiStep.bumpsState Ucvtf.sites s).regs := by rw [regs]; exact access
  have cr : (IsaWitness.Std.BtiStep.bumpsState Ucvtf.sites s).regs.FPCR = 0#64 := by rw [regs]; exact ctrl
  try dsimp only
  cases w
  · refine convertWrite _ _ _ _ _ (IsaWitness.Std.BtiStep.bumpsState Ucvtf.sites s) acc cr _ ?_
    simp only [regs]
    exact doubleOfInteger_everyPath _ _ _
  · refine convertWrite _ _ _ _ _ (IsaWitness.Std.BtiStep.bumpsState Ucvtf.sites s) acc cr _ ?_
    simp only [regs]
    exact floatOfInteger_everyPath _ _ _

private theorem toIntWrite (fmt : Format) (size : Convert.IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (s : State) (access : FPAccess s.regs) (ctrl : s.regs.FPCR = 0#64)
    (v : BitVec size.bits) (path : EveryPath (ToInt.convertAt (real := Rat) fmt size unsigned (readV n fmt.bits s.regs) 0#64 .towardZero 0) (· = v)) :
    ∃ t : State, (ToInt.program (real := Rat) fmt size d n unsigned).run s = .ok () t ∧
        t.regs.gpr = setInt s.regs.gpr d v := by
  unfold ToInt.program ToInt.programWithRounding ToInt.programCore
  apply enabled s access
  intro u regs
  have zero : fpcrAt s.regs = 0#64 := by simp [fpcrAt, ctrl]
  rw [IsaWitness.Std.Prog.run_peek, regs, zero]
  let k := fun _ : Bool => ToInt.transfer (real := Rat) fmt size d n unsigned 0#64 .towardZero 4196 4197 0
  obtain ⟨w, same, go⟩ := merging 0#64 rfl k u
  change ∃ t : State, (askMerging (fun _ => 0#64) k).run u = .ok () t ∧ _
  rw [go]
  obtain ⟨f, hw⟩ := same.regs
  let start := IsaWitness.Std.BtiStep.bumpsState [4196,4197] w
  have preRegs : start.regs = { u.regs with FPSR := f } :=
    (IsaWitness.Std.BtiStep.bumpsState_regs _ _).trans hw
  simp only [k, ToInt.transfer, runSites, IsaWitness.Std.Prog.run_peek, IsaWitness.Std.BtiStep.bumpsState_regs, hw, regs]
  change ∃ t : State, ((ToInt.convertAt (real := Rat) fmt size unsigned (readV n fmt.bits s.regs) 0#64 .towardZero 0).lower (ToInt.writeback size d)).run start = .ok () t ∧ _
  obtain ⟨y, t, hy, sameEnd, run⟩ := lower_run _ (ToInt.writeback size d) _ path start
  subst y
  rw [run, intEnd]
  refine ⟨_, rfl, ?_⟩
  obtain ⟨f, ht⟩ := sameEnd.regs
  change setInt t.regs.gpr d v = _
  rw [ht, preRegs, regs] <;> rfl

/-- FCVTZS writes the general result rounded toward zero at FPCR zero and leaves FPSR open. -/
theorem fcvtzs_program (w : FpWidth) (bti : Bool) (sf : BitVec 1) (d n : BitVec 5) :
    Fcvtzs.body Rat bti ⟨sf,w.code,n,d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps Fcvtzs.sites (eodW bti
        (ToInt.program (real := Rat) w.fmt (Fcvtzs.size ⟨sf,w.code,n,d⟩) d n.toFin false)) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault (IsaWitness.Std.BtiStep.bumpsState Fcvtzs.sites s) = false) →
      let sz := (if sf == 1#1 then Convert.IntSize.doubleword else Convert.IntSize.word)
      ∃ t : State, (Fcvtzs.body Rat bti ⟨sf,w.code,n,d⟩).run s = .ok () t ∧
        t.regs.gpr = setInt s.regs.gpr d (match w with
          | .d => integerOfDouble sz.bits false (readV n.toFin 64 s.regs)
          | .s => integerOfFloat sz.bits false (readV n.toFin 32 s.regs)) := by
  have step : Fcvtzs.body Rat bti ⟨sf,w.code,n,d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps Fcvtzs.sites (eodW bti
        (ToInt.program (real := Rat) w.fmt (Fcvtzs.size ⟨sf,w.code,n,d⟩) d n.toFin false)) := by
    simp only [Fcvtzs.body, IsaWitness.Forms.Impl.Case.ofLawful_prog]
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl safe
  rw [step, runSites]
  have pass (p : Prog) : (eodW bti p).run (IsaWitness.Std.BtiStep.bumpsState Fcvtzs.sites s) = p.run (IsaWitness.Std.BtiStep.bumpsState Fcvtzs.sites s) := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  have regs := IsaWitness.Std.BtiStep.bumpsState_regs Fcvtzs.sites s
  have acc : FPAccess (IsaWitness.Std.BtiStep.bumpsState Fcvtzs.sites s).regs := by rw [regs]; exact access
  have cr : (IsaWitness.Std.BtiStep.bumpsState Fcvtzs.sites s).regs.FPCR = 0#64 := by rw [regs]; exact ctrl
  try dsimp only
  cases w
  · refine toIntWrite _ _ _ _ _ (IsaWitness.Std.BtiStep.bumpsState Fcvtzs.sites s) acc cr _ ?_
    simp only [regs]
    exact integerOfDouble_everyPath _ _ _
  · refine toIntWrite _ _ _ _ _ (IsaWitness.Std.BtiStep.bumpsState Fcvtzs.sites s) acc cr _ ?_
    simp only [regs]
    exact integerOfFloat_everyPath _ _ _

/-- FCVTZU writes the general result rounded toward zero at FPCR zero and leaves FPSR open. -/
theorem fcvtzu_program (w : FpWidth) (bti : Bool) (sf : BitVec 1) (d n : BitVec 5) :
    Fcvtzu.body Rat bti ⟨sf,w.code,n,d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps Fcvtzu.sites (eodW bti
        (ToInt.program (real := Rat) w.fmt (Fcvtzu.size ⟨sf,w.code,n,d⟩) d n.toFin true)) ∧
    ∀ s : State, FPAccess s.regs → s.regs.FPCR = 0#64 →
      (bti = true → btiFault (IsaWitness.Std.BtiStep.bumpsState Fcvtzu.sites s) = false) →
      let sz := (if sf == 1#1 then Convert.IntSize.doubleword else Convert.IntSize.word)
      ∃ t : State, (Fcvtzu.body Rat bti ⟨sf,w.code,n,d⟩).run s = .ok () t ∧
        t.regs.gpr = setInt s.regs.gpr d (match w with
          | .d => integerOfDouble sz.bits true (readV n.toFin 64 s.regs)
          | .s => integerOfFloat sz.bits true (readV n.toFin 32 s.regs)) := by
  have step : Fcvtzu.body Rat bti ⟨sf,w.code,n,d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps Fcvtzu.sites (eodW bti
        (ToInt.program (real := Rat) w.fmt (Fcvtzu.size ⟨sf,w.code,n,d⟩) d n.toFin true)) := by
    simp only [Fcvtzu.body, IsaWitness.Forms.Impl.Case.ofLawful_prog]
    cases w <;> rfl
  refine ⟨step, ?_⟩
  intro s access ctrl safe
  rw [step, runSites]
  have pass (p : Prog) : (eodW bti p).run (IsaWitness.Std.BtiStep.bumpsState Fcvtzu.sites s) = p.run (IsaWitness.Std.BtiStep.bumpsState Fcvtzu.sites s) := by
    cases bti with
    | false => rfl
    | true => exact eodRun true p _ (safe rfl)
  rw [pass]
  have regs := IsaWitness.Std.BtiStep.bumpsState_regs Fcvtzu.sites s
  have acc : FPAccess (IsaWitness.Std.BtiStep.bumpsState Fcvtzu.sites s).regs := by rw [regs]; exact access
  have cr : (IsaWitness.Std.BtiStep.bumpsState Fcvtzu.sites s).regs.FPCR = 0#64 := by rw [regs]; exact ctrl
  try dsimp only
  cases w
  · refine toIntWrite _ _ _ _ _ (IsaWitness.Std.BtiStep.bumpsState Fcvtzu.sites s) acc cr _ ?_
    simp only [regs]
    exact integerOfDouble_everyPath _ _ _
  · refine toIntWrite _ _ _ _ _ (IsaWitness.Std.BtiStep.bumpsState Fcvtzu.sites s) acc cr _ ?_
    simp only [regs]
    exact integerOfFloat_everyPath _ _ _

end IsaWitness.Release.Export.TwoRunFpConvert
end
