/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.NzcvCycleReady
public import IsaWitness.Std.Forms.ScalarFP.CompareValue
import all IsaWitness.Std.Forms.Conditional.Common
import all IsaWitness.Std.Forms.ScalarFP.CompareValue
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Forms IsaWitness.Std.Forms.ScalarFP
open IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.UserView.Decode.ScalarFpSafety
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

private theorem set_keeps_other {κ α : Type} [DecidableEq κ] (f : RegMap κ α)
    (key other : κ) (value : α) (different : other ≠ key) :
    (f.set key value).set other (f other) = f.set key value := by
  have unchanged : (f.set key value) other = f other := RegMap.set_ne f value different
  rw [← unchanged]
  exact LocAlg.regmap_set_self _ _

private theorem recordSample_patch (s : State) (taken : Bool) :
    W CycleExecuteFrames.bookkeepingReg (Conditional.recordSample taken s.regs) s =
      {s with regs := Conditional.recordSample taken s.regs} := by
    simp [W, CycleExecuteFrames.bookkeepingReg, Conditional.recordSample, Register.SPESampleOpType_set,
      Register.SPESampleEvents, Register.SPESampleClass, Register.SPESampleSubclass,
      Regs.ref_BitVec_64, Regs.ref_BitVec_2, Regs.ref_BitVec_8, LocAlg.regmap_set_self]
    let events := Conditional.eventBits taken (s.regs.bank_BitVec_64 .SPESampleEvents)
    have unchangedAt (k : Bank_BitVec_64) (hk : k ≠ .SPESampleEvents) :=
      set_keeps_other s.regs.bank_BitVec_64 .SPESampleEvents k events hk
    rw [unchangedAt .PMICNTR_EL0 (by decide), unchangedAt .PMOVSSET_EL0 (by decide),
      unchangedAt .PMOVSCLR_EL0 (by decide), unchangedAt .PMCCNTR_EL0 (by decide)]

private theorem security_of_same_features (r old : Regs) (features : r.FeatureImpl = old.FeatureImpl)
    (scr : Register.SCR_EL3.get r = Register.SCR_EL3.get old) (ready : NonSecureCycle old) : NonSecureCycle r := by
  have featureSame := featureAt_congr (r := r) (r' := old) features
  have level : Regime.haveEL r EL3 = Regime.haveEL old EL3 := by
    simp only [Regime.haveEL, featureSame]
  change featureAt r .FEAT_RME = false ∧ Regime.haveEL r EL3 = true ∧ _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r) = 1#1
  rw [featureSame, level, scr]
  exact ready

theorem cycleExecReady_recordSample (s : State) (taken : Bool) (phase : CycleExecReady s) :
    CycleExecReady { s with regs := Conditional.recordSample taken s.regs } := by
  let r := Conditional.recordSample taken s.regs
  obtain ⟨step, ns⟩ := (cycleExecReady_iff s).1 phase
  apply (cycleExecReady_iff _).2
  constructor
  · rw [← recordSample_patch s taken]
    exact CycleExecuteFrames.stepReady_bookkeeping s r step
  · have sameFeatures : r.FeatureImpl = s.regs.FeatureImpl := by
      simp only [r, Conditional.recordSample, Register.SPESampleOpType_set, Register.SPESampleClass,
        Register.SPESampleSubclass, Register.SPESampleEvents, Regs.ref_BitVec_2, Regs.ref_BitVec_8,
        Regs.ref_BitVec_64]
    apply security_of_same_features r s.regs sameFeatures _ ns
    change (s.regs.bank_BitVec_64.set .SPESampleEvents (Conditional.eventBits taken (s.regs.bank_BitVec_64 .SPESampleEvents))) .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3
    exact RegMap.set_ne _ _ (by decide)

theorem compareFinish_ready (sample : Option Bool) (flags : BitVec 4) (s : State) (phase : CycleExecReady s) :
    ∃ t, (Compare.finish sample flags).run s = .ok () t ∧ CycleExecReady t := by
  let t := {s with regs := AddSubImm.setNZCV flags s.regs}
  have changed : CycleExecReady t := cycleExecReady_nzcv s flags phase
  cases sample with
  | none => exact ⟨t,rfl,changed⟩
  | some sampled =>
    simp only [Compare.finish, Prog.run_setRegs, Option.elim, Conditional.sampleProg, Prog.run_test]
    split
    · exact ⟨_, rfl, cycleExecReady_recordSample t sampled changed⟩
    · exact ⟨t, rfl, changed⟩
end IsaWitness.Std.UserView.Decode.ScalarFpSafety
end
