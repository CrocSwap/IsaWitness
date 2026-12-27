/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpException

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpException
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
namespace IsaWitness.ModelIface.Decode.CoreFpSupport
set_option autoImplicit false
set_option maxRecDepth 20000

/-- A read of FPCR never shows an enabled trap, whatever the register holds. -/
theorem readDisabled (s : State) :
    ∃ v, FPCR_read () s = .ok v s ∧ ∀ except, trapEnabled except v = false := by
  refine ⟨fpcrAt s.regs, fpcr_read_run s, fun except => ?_⟩
  rw [trapEnabled_bit, fpcrAt, BitVec.getLsbD_and]
  cases except <;> simp [cumulativeBit]

/-- A floating-point exception sets its flag in FPSR and nothing else happens to the registers. -/
theorem onlyFlag
    [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (except : FPExc) :
    ∃ v t, FPCR_read () s = .ok v s ∧ FPProcessException except v s = .ok () t ∧
      t.regs = setCumulative except s.regs := by
  obtain ⟨v, read, off⟩ := readDisabled s
  have run := processException_run except v s cfg .done
  have gate : (processException except v .done).run s =
      .ok () {bumpState 890 s with regs := setCumulative except s.regs} := by
    simp only [processException, Prog.run, exceptionGate, off, Bool.false_eq_true, ↓reduceIte, setFlag, bind,
      EStateM.bind, occLabel_run]
    rfl
  rw [gate] at run
  cases h : FPProcessException except v s with
  | ok a t =>
    cases a
    simp only [EStateM.bind, h] at run
    exact ⟨v, t, read, h, congrArg (fun r => match r with
      | .ok _ (u : State) => u.regs
      | .error _ u => u.regs) run⟩
  | error e t =>
    simp only [EStateM.bind, h] at run
    cases run

end IsaWitness.ModelIface.Decode.CoreFpSupport
