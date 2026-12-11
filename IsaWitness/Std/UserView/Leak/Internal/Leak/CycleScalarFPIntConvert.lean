/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPCompare
public import IsaWitness.Std.Forms.ScalarFP.ConvertForms
public import IsaWitness.Std.Forms.ScalarFP.ToIntForms
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPCompare
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPArithmetic
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPOccurrence
import all IsaWitness.Std.Forms.ScalarFP.Control
import all IsaWitness.Std.Forms.ScalarFP.ConvertValue
import all IsaWitness.Std.Forms.ScalarFP.ToIntValue
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPNaNControl
import all IsaWitness.Std.Forms.ScalarFP.FixedPointValue
import all IsaWitness.Std.Forms.ScalarFP.Round
import all IsaWitness.Std.Forms.ScalarFP.Early
import all IsaWitness.Std.Forms.ScalarFP.Effects
import all IsaWitness.Std.Forms.ScalarFP.Exception
public import Sail.AbstractRealRat

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.ScalarFP
set_option autoImplicit false

private theorem paired_fpMerge (fpcr : BitVec 64) {left right : Bool → Prog}
    (tails : ∀ merge, PureProgramPair (left merge) (right merge)) :
    PureProgramPair (askMerging (fun _ => fpcr) left) (askMerging (fun _ => fpcr) right) := by
  intro s1 s2 t1 t2 regs rest h1 h2
  have same : mergePlan fpcr s1.regs = mergePlan fpcr s2.regs := by
    have ctrl (full : Bool) : mergeIfFull fpcr full s1.regs = mergeIfFull fpcr full s2.regs := by
      unfold mergeIfFull
      rw [publicFeature .FEAT_AFP regs]
    unfold mergePlan
    rw [publicStreaming regs, sameFullA64Plan regs, ctrl true, ctrl (fullA64Plan s2.regs).1]
  simp only [askMerging_run] at h1 h2
  rw [← same] at h2
  exact (PureProgramPair.bumps _ (tails _)).paired s1 s2 t1 t2 regs rest
    (by rw [BtiStep.run_bumps]; exact h1) (by rw [BtiStep.run_bumps]; exact h2)

private theorem constantResult_pair (d : BitVec 5) (a b : BitVec 64) :
    PureProgramPair (GprResult.prog [] d (fun _ => a)) (GprResult.prog [] d (fun _ => b)) := by
  apply PureProgramPair.bumps
  apply PureProgramPair.setRegs
  · intro loc mem
    unfold GprResult.footprint at mem
    split at mem
    · rw [List.mem_singleton] at mem
      subst loc
      rfl
    · cases mem
  · exact PureProgramPair.done

private noncomputable def fixedToInt (real : Type) [SailReal real] [SailReal.Laws real]
    (fmt : Format) (size : Convert.IntSize) (d : BitVec 5) (a : BitVec fmt.bits) (fpcr : BitVec 64)
    (unsigned : Bool) : Prog :=
  askMerging (fun _ => fpcr) fun _ =>
    BtiStep.bumps [4196, 4197] <|
      (ToInt.floatToInteger (real := real) fmt size unsigned a fpcr).lower (ToInt.writeback size d)

private theorem toInt_readback (real : Type) [SailReal real] [SailReal.Laws real]
    (fmt : Format) (size : Convert.IntSize) (d : BitVec 5) (n : Fin 32) (unsigned : Bool) (s : State) :
    (ToInt.program (real := real) fmt size d n unsigned).run s =
      (checkFpen (fixedToInt real fmt size d (SimdReg.readV n fmt.bits s.regs) (fpcrAt s.regs) unsigned)).run s := by
  unfold ToInt.program ToInt.programWithRounding ToInt.programCore
  apply checkFpen_congr_at
  intro t regs
  simp only [Prog.run_peek, regs, fixedToInt, askMerging_run, ToInt.transfer,
    BtiStep.run_bumps, BtiStep.bumpsState_regs, ToInt.floatToInteger, ToInt.floatToIntegerWithRounding]

private theorem toIntProgram_pair (real : Type) [SailReal real] [SailReal.Laws real]
    (fmt : Format) (size : Convert.IntSize) (d : BitVec 5) (n : Fin 32) (unsigned : Bool)
    (s1 s2 t1 t2 : State) (fpcr : PublicFPControl s1 s2)
    (source : PublicFPOperands (SimdReg.readV n fmt.bits) s1 s2)
    (regs : UserContentRegsEq s1.regs s2.regs)
    (rest : {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2)
    (left : (ToInt.program (real := real) fmt size d n unsigned).run s1 = .ok () t1)
    (right : (ToInt.program (real := real) fmt size d n unsigned).run s2 = .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
  rw [toInt_readback] at left right
  rw [← source.eq, ← fpcr.fpcrAt_eq] at right
  have paired : PureProgramPair (fixedToInt real fmt size d (SimdReg.readV n fmt.bits s1.regs)
      (fpcrAt s1.regs) unsigned) (fixedToInt real fmt size d (SimdReg.readV n fmt.bits s1.regs)
      (fpcrAt s1.regs) unsigned) :=
    paired_fpMerge _ fun _ => PureProgramPair.bumps _ (Effects.lower_publicPair _ fun _ =>
      constantResult_pair _ _ _)
  exact (PureProgramPair.checkFpen paired).paired s1 s2 t1 t2 regs rest left right

private noncomputable def fixedFromInt (real : Type) [SailReal real] [SailReal.Laws real]
    (fmt : Format) (size : Convert.IntSize) (d : Fin 32) (a : BitVec size.bits) (fpcr : BitVec 64)
    (unsigned : Bool) : Prog :=
  askMerging (fun _ => fpcr) fun merge =>
    BtiStep.bumps [4196, 4197] <| .peek (Convert.seedAt d merge) fun seed =>
      (Convert.integerToFloat (real := real) fmt size unsigned a fpcr).lower (Convert.writeback fmt d merge seed)

private theorem fromInt_readback (real : Type) [SailReal real] [SailReal.Laws real]
    (fmt : Format) (size : Convert.IntSize) (d : Fin 32) (n : BitVec 5) (unsigned : Bool) (s : State) :
    (Convert.program (real := real) fmt size d n unsigned).run s =
      (checkFpen (fixedFromInt real fmt size d (Convert.readInt size n s.regs) (fpcrAt s.regs) unsigned)).run s := by
  unfold Convert.program Convert.programAt
  apply checkFpen_congr_at
  intro t regs
  simp only [Prog.run_peek, regs, fixedFromInt, askMerging_run, Convert.transfer,
    BtiStep.run_bumps, BtiStep.bumpsState_regs, Convert.integerToFloat]

private theorem pair_convert_writeback (fmt : Format) (d : Fin 32) (merge : Bool)
    (seed1 seed2 : BitVec 128) (v : BitVec fmt.bits) :
    PureProgramPair (Convert.writeback fmt d merge seed1 v) (Convert.writeback fmt d merge seed2 v) := by
  cases merge
  · exact writeV_publicPair d (fun _ => VectorLanes.insert (0 : BitVec fmt.bits) 0 fmt.bits v)
      (fun _ => VectorLanes.insert (0 : BitVec fmt.bits) 0 fmt.bits v)
  · exact writeV_publicPair d (fun _ => VectorLanes.insert seed1 0 fmt.bits v)
      (fun _ => VectorLanes.insert seed2 0 fmt.bits v)

private theorem fromIntProgram_pair (real : Type) [SailReal real] [SailReal.Laws real]
    (fmt : Format) (size : Convert.IntSize) (d : Fin 32) (n : BitVec 5) (unsigned : Bool)
    (s1 s2 t1 t2 : State) (fpcr : PublicFPControl s1 s2)
    (source : PublicFPOperands (Convert.readInt size n) s1 s2)
    (regs : UserContentRegsEq s1.regs s2.regs)
    (rest : {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2)
    (left : (Convert.program (real := real) fmt size d n unsigned).run s1 = .ok () t1)
    (right : (Convert.program (real := real) fmt size d n unsigned).run s2 = .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
  rw [fromInt_readback] at left right
  rw [← source.eq, ← fpcr.fpcrAt_eq] at right
  have paired : PureProgramPair (fixedFromInt real fmt size d (Convert.readInt size n s1.regs)
      (fpcrAt s1.regs) unsigned) (fixedFromInt real fmt size d (Convert.readInt size n s1.regs)
      (fpcrAt s1.regs) unsigned) := by
    apply paired_fpMerge
    intro merge
    apply PureProgramPair.bumps
    intro u1 u2 v1 v2 regs' rest' l r
    simp only [Prog.run_peek] at l r
    exact (Effects.lower_publicPair _ (pair_convert_writeback fmt d merge
      (Convert.seedAt d merge u1.regs) (Convert.seedAt d merge u2.regs))).paired
      u1 u2 v1 v2 regs' rest' l r
  exact (PureProgramPair.checkFpen paired).paired s1 s2 t1 t2 regs rest left right

private theorem lawfulConvertBody_pair {α : Format → Type}
    (real : Type) [SailReal real] (sites : List Nat) (ftype : BitVec 2) (bti : Bool)
    (read : (fmt : Format) → Regs → α fmt)
    (valid : (real : Type) → [SailReal real] → [SailReal.Laws real] → Format → Prog)
    (h : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (fmt : Format) (u1 u2 v1 v2 : State),
      PublicFPControl u1 u2 → PublicFPOperands (read fmt) u1 u2 → UserContentRegsEq u1.regs u2.regs →
      {u1 with regs := u2.regs, mem := u2.mem, events := u2.events} = u2 →
      (valid real fmt).run u1 = .ok () v1 → (valid real fmt).run u2 = .ok () v2 →
      UserContentRegsEq v1.regs v2.regs ∧
        {v1 with regs := v2.regs, mem := v2.mem, events := v2.events} = v2)
    (s1 s2 t1 t2 : State)
    (inputs : ScalarCalculationInputs ftype read s1 s2)
    (regs : UserContentRegsEq s1.regs s2.regs)
    (rest : {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2)
    (left : ((Case.ofLawful [] (fun real _ _ (_ : Unit) =>
      BtiStep.bumps sites (selectedEod ftype bti (fun fmt => EodCases.eodW bti (valid real fmt)))) .done).prog real ()).run s1 =
        .ok () t1)
    (right : ((Case.ofLawful [] (fun real _ _ (_ : Unit) =>
      BtiStep.bumps sites (selectedEod ftype bti (fun fmt => EodCases.eodW bti (valid real fmt)))) .done).prog real ()).run s2 =
        .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
  classical
  by_cases laws : SailReal.Laws real
  · letI := laws
    simp only [Case.ofLawful_prog, BtiStep.run_bumps] at left right
    let u1 := BtiStep.bumpsState sites s1
    let u2 := BtiStep.bumpsState sites s2
    have r1 : u1.regs = s1.regs := BtiStep.bumpsState_regs _ _
    have r2 : u2.regs = s2.regs := BtiStep.bumpsState_regs _ _
    have fpcr : PublicFPControl u1 u2 := PublicFPControl.intro (by
      rw [r1, r2]
      exact inputs.1)
    have regs' : UserContentRegsEq u1.regs u2.regs := by rwa [r1, r2]
    exact selectedEod_publicPair ftype bti _ u1 u2 t1 t2 regs' (fun fmt selected l r => by
      have data : PublicFPOperands (read fmt) u1 u2 := PublicFPOperands.intro (by
        rw [r1, r2]
        exact (inputs.2 fmt selected).eq)
      exact h real fmt u1 u2 t1 t2 fpcr data regs' (bumpsState_rest_eq sites s1 s2 rest)
        (run_eodTail bti _ _ _ l) (run_eodTail bti _ _ _ r)) left right
  · simp only [Case.ofLawful, dite_eq_right laws, Prog.run_done] at left right
    cases left
    cases right
    exact ⟨regs, rest⟩


theorem scvtf_formStepSoundOn :
    FormStepSoundOn (classifyForm Scvtf.witness) Scvtf.witness
      (fun x => ScalarCalculationInputs x.ftype (fun _ => Convert.readInt (Scvtf.size x) x.rn)) := by
  refine pureRealEod_formStepSoundOn Scvtf.witness Scvtf.body rfl (Or.inr rfl) _ ?_ ?_
  · intro x s1 s2 inputs
    exact scalarCalcInput_prefix x.ftype (fun _ => Convert.readInt (Scvtf.size x) x.rn) Scvtf.form.seeIndex []
      (by intro fmt r; cases Scvtf.size x <;> rfl) inputs
  · intro real _ bti x s1 s2 t1 t2 inputs regs rest left right
    exact lawfulConvertBody_pair real Scvtf.sites x.ftype bti (fun _ => Convert.readInt (Scvtf.size x) x.rn)
      (fun real _ _ fmt => Convert.program (real := real) fmt (Scvtf.size x) (Scvtf.dst x) x.rn false)
      (fun real _ _ fmt => fromIntProgram_pair real fmt (Scvtf.size x) (Scvtf.dst x) x.rn false)
      s1 s2 t1 t2 inputs regs rest left right

theorem ucvtf_formStepSoundOn :
    FormStepSoundOn (classifyForm Ucvtf.witness) Ucvtf.witness
      (fun x => ScalarCalculationInputs x.ftype (fun _ => Convert.readInt (Ucvtf.size x) x.rn)) := by
  refine pureRealEod_formStepSoundOn Ucvtf.witness Ucvtf.body rfl (Or.inr rfl) _ ?_ ?_
  · intro x s1 s2 inputs
    exact scalarCalcInput_prefix x.ftype (fun _ => Convert.readInt (Ucvtf.size x) x.rn) Ucvtf.form.seeIndex []
      (by intro fmt r; cases Ucvtf.size x <;> rfl) inputs
  · intro real _ bti x s1 s2 t1 t2 inputs regs rest left right
    exact lawfulConvertBody_pair real Ucvtf.sites x.ftype bti (fun _ => Convert.readInt (Ucvtf.size x) x.rn)
      (fun real _ _ fmt => Convert.program (real := real) fmt (Ucvtf.size x) (Ucvtf.dst x) x.rn true)
      (fun real _ _ fmt => fromIntProgram_pair real fmt (Ucvtf.size x) (Ucvtf.dst x) x.rn true)
      s1 s2 t1 t2 inputs regs rest left right

theorem fcvtzs_formStepSoundOn :
    FormStepSoundOn (classifyForm Fcvtzs.witness) Fcvtzs.witness
      (fun x => ScalarCalculationInputs x.ftype (fun fmt => SimdReg.readV (Fcvtzs.src x) fmt.bits)) := by
  refine pureRealEod_formStepSoundOn Fcvtzs.witness Fcvtzs.body rfl (Or.inr rfl) _ ?_ ?_
  · intro x s1 s2 inputs
    exact scalarCalcInput_prefix x.ftype (fun fmt => SimdReg.readV (Fcvtzs.src x) fmt.bits) Fcvtzs.form.seeIndex []
      (fun _ _ => rfl) inputs
  · intro real _ bti x s1 s2 t1 t2 inputs regs rest left right
    exact lawfulConvertBody_pair real Fcvtzs.sites x.ftype bti (fun fmt => SimdReg.readV (Fcvtzs.src x) fmt.bits)
      (fun real _ _ fmt => ToInt.program (real := real) fmt (Fcvtzs.size x) x.rd (Fcvtzs.src x) false)
      (fun real _ _ fmt => toIntProgram_pair real fmt (Fcvtzs.size x) x.rd (Fcvtzs.src x) false)
      s1 s2 t1 t2 inputs regs rest left right

theorem fcvtzu_formStepSoundOn :
    FormStepSoundOn (classifyForm Fcvtzu.witness) Fcvtzu.witness
      (fun x => ScalarCalculationInputs x.ftype (fun fmt => SimdReg.readV (Fcvtzu.src x) fmt.bits)) := by
  refine pureRealEod_formStepSoundOn Fcvtzu.witness Fcvtzu.body rfl (Or.inr rfl) _ ?_ ?_
  · intro x s1 s2 inputs
    exact scalarCalcInput_prefix x.ftype (fun fmt => SimdReg.readV (Fcvtzu.src x) fmt.bits) Fcvtzu.form.seeIndex []
      (fun _ _ => rfl) inputs
  · intro real _ bti x s1 s2 t1 t2 inputs regs rest left right
    exact lawfulConvertBody_pair real Fcvtzu.sites x.ftype bti (fun fmt => SimdReg.readV (Fcvtzu.src x) fmt.bits)
      (fun real _ _ fmt => ToInt.program (real := real) fmt (Fcvtzu.size x) x.rd (Fcvtzu.src x) true)
      (fun real _ _ fmt => toIntProgram_pair real fmt (Fcvtzu.size x) x.rd (Fcvtzu.src x) true)
      s1 s2 t1 t2 inputs regs rest left right

private def integerSourceState (s : State) (value : BitVec 64) : State :=
  {s with regs := {s.regs with gpr := s.regs.gpr.set 0 value}}

private theorem integerSources_differ (s : State) :
    ∃ left right, UserContentRegsEq left.regs right.regs ∧ PublicFPControl left right ∧
      ¬ ScalarCalculationInputs 0#2 (fun _ => Convert.readInt .word 0#5) left right := by
  let left := integerSourceState s 0
  let right := integerSourceState s 1
  have regs : UserContentRegsEq left.regs right.regs := userContentRegsEq_of_key (d := s.regs) rfl
  refine ⟨left, right, regs, PublicFPControl.intro rfl, ?_⟩
  intro premises
  have word := (premises.2 .single rfl).eq
  change Forms.AddSubShift.rd32 0 left.regs = Forms.AddSubShift.rd32 0 right.regs at word
  simp [left, right, integerSourceState, Forms.AddSubShift.rd32] at word

private theorem vectorSources_differ (s : State) :
    ∃ left right, UserContentRegsEq left.regs right.regs ∧ PublicFPControl left right ∧
      ¬ ScalarCalculationInputs 0#2 (fun fmt => SimdReg.readV 0 fmt.bits) left right := by
  let left := nanSourceState s 0
  let right := nanSourceState s 0x7fc00000
  refine ⟨left, right, nanSources_public s _ _, PublicFPControl.intro rfl, ?_⟩
  intro premises
  have source := (premises.2 .single rfl).eq
  change SimdReg.readV 0 32 left.regs = SimdReg.readV 0 32 right.regs at source
  rw [nanSource_read, nanSource_read] at source
  exact (by decide : (0#32) ≠ 0x7fc00000#32) source

theorem scvtf_operandsDependOnUser (s : State) :
    let x : Scvtf.Fields := ⟨0, 0, 0, 1⟩
    ∃ left right, UserContentRegsEq left.regs right.regs ∧ PublicFPControl left right ∧
      ¬ ScalarCalculationInputs x.ftype (fun _ => Convert.readInt (Scvtf.size x) x.rn) left right :=
  integerSources_differ s

theorem ucvtf_operandsDependOnUser (s : State) :
    let x : Ucvtf.Fields := ⟨0, 0, 0, 1⟩
    ∃ left right, UserContentRegsEq left.regs right.regs ∧ PublicFPControl left right ∧
      ¬ ScalarCalculationInputs x.ftype (fun _ => Convert.readInt (Ucvtf.size x) x.rn) left right :=
  integerSources_differ s

theorem fcvtzs_operandsDependOnUser (s : State) :
    let x : Fcvtzs.Fields := ⟨0, 0, 0, 1⟩
    ∃ left right, UserContentRegsEq left.regs right.regs ∧ PublicFPControl left right ∧
      ¬ ScalarCalculationInputs x.ftype (fun fmt => SimdReg.readV (Fcvtzs.src x) fmt.bits) left right :=
  vectorSources_differ s

theorem fcvtzu_operandsDependOnUser (s : State) :
    let x : Fcvtzu.Fields := ⟨0, 0, 0, 1⟩
    ∃ left right, UserContentRegsEq left.regs right.regs ∧ PublicFPControl left right ∧
      ¬ ScalarCalculationInputs x.ftype (fun fmt => SimdReg.readV (Fcvtzu.src x) fmt.bits) left right :=
  vectorSources_differ s

/-- The zero conversion advances only its entry site. A nonzero word
enters rounding and reaches its first operand-dependent occurrence. -/
theorem convertInteger_roundingChoice (unsigned : Bool) :
    Convert.integerToFloat (real := Rat) .single .word unsigned 0#32 0#64 =
      .bump 899 (.pure (IsaWitness.Std.Forms.ScalarFP.zero .single 0#1)) ∧
    ∃ pureDraw recorded tail,
      Convert.integerToFloat (real := Rat) .single .word unsigned 1#32 0#64 =
        .bump 899 (.choose 891 (Undef.bits 32) pureDraw recorded tail) := by
  cases unsigned <;> constructor
  all_goals first | rfl | exact ⟨_, _, _, rfl⟩

/-- For both signed and unsigned word destinations, a quiet NaN signals
invalid operation at site 890. The zero input follows the same saturation
tail with no invalid operation. -/
theorem convertToWord_nan_changesOccurrence (unsigned : Bool) (s : State) :
    ∃ left right,
      ((ToFixed.fromUnpacked .single 0 .towardZero unsigned (.FPType_Zero, 0#1, (0 : Rat))
        0#64).lower (fun _ => .done)).run s = .ok () left ∧
      ((ToFixed.fromUnpacked .single 0 .towardZero unsigned (.FPType_QNaN, 0#1, (0 : Rat))
        0#64).lower (fun _ => .done)).run s = .ok () right ∧
      right.choiceOcc.getD 890 0 = left.choiceOcc.getD 890 0 + 1 := by
  have floorZero : round_down (0 : Rat) = 0 := rfl
  have subZero : sub_real (0 : Rat) (to_real 0) = 0 := by simp [sub_real, to_real, Rat.zero_add]
  have exactZero : ((0 : Rat) != 0) = false := rfl
  have noRoundUp : ToFixed.roundUp .towardZero (0 : Rat) 0 = false := rfl
  have noSaturation (signedness : Bool) : (ToFixed.saturate .single signedness 0).2 = false := by
    cases signedness <;> rfl
  let sites := 1147 :: ToFixed.saturationSites unsigned
  let left := BtiStep.bumpsState sites s
  let right := {BtiStep.bumpsState (890 :: sites) s with regs := setCumulative .FPExc_InvalidOp s.regs}
  refine ⟨left, right, ?_, ?_, ?_⟩
  · cases unsigned <;>
      simp (config := {decide := true}) only [ToFixed.fromUnpacked, Effects.lower, ToFixed.scale,
        floorZero, subZero, exactZero, noRoundUp, ↓reduceIte, ToFixed.resultBumps, ToFixed.saturationSites,
        ToFixed.finishing, noSaturation, Bool.false_eq_true, Pure.pure,
        Prog.run_bump, Prog.run_done, left, sites, BtiStep.bumpsState, List.foldl, List.foldr]
  · cases unsigned <;>
      simp (config := {decide := true}) only [ToFixed.fromUnpacked, Bind.bind, Effects.bind, Effects.signal,
        Effects.lower, processException, exceptionGate, setFlag, Prog.run_bump, Prog.run_setRegs, ↓reduceIte,
        ToFixed.scale, floorZero, subZero, exactZero, noRoundUp, ToFixed.resultBumps, ToFixed.saturationSites,
        ToFixed.finishing, noSaturation, Bool.false_eq_true, Pure.pure, Prog.run_done,
        right, sites, BtiStep.bumpsState, List.foldl, List.foldr] <;> rfl
  · cases unsigned <;>
      simp (config := {decide := true}) only [left, right, sites, ToFixed.saturationSites,
        BtiStep.bumpsState, List.foldl, bumpState, Std.ExtHashMap.getD_insert, ↓reduceIte]

end IsaWitness.Std.Leak
end
