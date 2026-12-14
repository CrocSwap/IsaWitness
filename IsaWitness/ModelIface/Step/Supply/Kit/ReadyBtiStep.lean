/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep
set_option autoImplicit false
open IsaWitness.Std.ReadyBtiStep
open IsaWitness.Std
namespace IsaWitness.ModelIface.Step.Supply.Kit.ReadyBtiStep
variable {F : Type}
theorem step_off {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F}
    {ks : List Nat}
    (hdec : RangedBtiStep.DecodeEq enc body f ks) (hexec : ReadyBtiStep.ExecEq body E) (real : Type)
        [SailReal real] (x : F) (pc : Int) (s : State)
    (ready : UserReady f s) (h : (caseOff E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOff E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = false := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s ready]
  simp only [caseOff, decodePrefix, Prog.run_setRegs, run_bumps]
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2
  have cfg : ExecutionConfig s2.regs := by rw [← hs2]; exact preparedConfig ready _ _
  have hb2 : featureAt s2.regs .FEAT_BTI = false := by rw [← hs2, bumpsState_regs]; exact hbti
  simp only [EStateM.bind, eod_off s2 hb2]
  exact hexec x _ cfg

theorem step_on {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F}
    {ks : List Nat}
    (hdec : RangedBtiStep.DecodeEq enc body f ks) (hexec : ReadyBtiStep.ExecEq body E) (real : Type)
        [SailReal real] (x : F) (pc : Int) (s : State)
    (ready : UserReady f s) (h : (caseOn E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOn E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = true := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s ready]
  simp only [caseOn, decodePrefix, Prog.run_setRegs, run_bumps, Prog.run_test]
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2
  have cfg : ExecutionConfig s2.regs := by rw [← hs2]; exact preparedConfig ready _ _
  have hb2 : featureAt s2.regs .FEAT_BTI = true := by rw [← hs2, bumpsState_regs]; exact hbti
  have nrw : s2.regs.PSTATE.nRW = 0#1 := by rw [← hs2, bumpsState_regs]; exact ready.aarch64
  have aa : featureAt s2.regs .FEAT_AA64EL0 = true := by
      rw [← hs2, bumpsState_regs]; exact ready.aa64el0
  simp only [EStateM.bind, eod_on_btc s2 hb2 nrw aa, btc_run s2 hb2 nrw aa]
  cases hb : btiFault s2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hexec x _ cfg
  · simp only [↓reduceIte, Prog.run_call, Call.run, Exc.run, bteAt_run]
    obtain ⟨e, s', he⟩ := (ae_bte (pcBits s2)).err s2
    rw [he]

namespace Retry
open RangedBtiStep (DecodeEq)
theorem step_off {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F}
    {ks : List Nat}
    (hdec : DecodeEq enc body f ks)
    (hexec : ReadyBtiStep.ExecEq body E) (real : Type) [SailReal real] (x : F)
        (pc : Int) (s : State)
    (ready : UserReady f s) (h : (caseOff E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOff E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = false := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s ready]
  simp only [caseOff, decodePrefix, Prog.run_setRegs, run_bumps]
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2
  have cfg : ExecutionConfig s2.regs := by rw [← hs2]; exact preparedConfig ready _ _
  have hb2 : featureAt s2.regs .FEAT_BTI = false := by rw [← hs2, bumpsState_regs]; exact hbti
  simp only [EStateM.bind, eod_off s2 hb2]
  exact hexec x _ cfg

theorem step_on {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F}
    {ks : List Nat}
    (hdec : DecodeEq enc body f ks)
    (hexec : ReadyBtiStep.ExecEq body E) (real : Type) [SailReal real] (x : F)
        (pc : Int) (s : State)
    (ready : UserReady f s) (h : (caseOn E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOn E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = true := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s ready]
  simp only [caseOn, decodePrefix, Prog.run_setRegs, run_bumps, Prog.run_test]
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2
  have cfg : ExecutionConfig s2.regs := by rw [← hs2]; exact preparedConfig ready _ _
  have hb2 : featureAt s2.regs .FEAT_BTI = true := by rw [← hs2, bumpsState_regs]; exact hbti
  have nrw : s2.regs.PSTATE.nRW = 0#1 := by rw [← hs2, bumpsState_regs]; exact ready.aarch64
  have aa : featureAt s2.regs .FEAT_AA64EL0 = true := by
      rw [← hs2, bumpsState_regs]; exact ready.aa64el0
  simp only [EStateM.bind, eod_on_btc s2 hb2 nrw aa, btc_run s2 hb2 nrw aa]
  cases hb : btiFault s2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hexec x _ cfg
  · simp only [↓reduceIte, Prog.run_call, Call.run, Exc.run, bteAt_run]
    obtain ⟨e, s', he⟩ := (ae_bte (pcBits s2)).err s2
    rw [he]

end Retry
end IsaWitness.ModelIface.Step.Supply.Kit.ReadyBtiStep

namespace IsaWitness.Std.ReadyBtiStep
export IsaWitness.ModelIface.Step.Supply.Kit.ReadyBtiStep (step_off step_on)
end IsaWitness.Std.ReadyBtiStep

namespace IsaWitness.Std.ReadyBtiStep.Retry
export IsaWitness.ModelIface.Step.Supply.Kit.ReadyBtiStep.Retry (step_off step_on)
end IsaWitness.Std.ReadyBtiStep.Retry
