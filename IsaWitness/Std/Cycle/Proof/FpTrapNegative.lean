/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Exception
import all IsaWitness.Std.Forms.ScalarFP.Exception
import all IsaWitness.Std.Forms.ScalarFP.Exception.Defs
import all IsaWitness.Std.Model.SimdAccess.Defs

/-! # D387 negative control, layer 1: a scalar FP chain writes FPSR, then enters the FP trap

`FPRound` signals `Underflow` (or `Overflow`) before `Inexact`. With `FPCR.UFE = 0` (bit 11) and `FPCR.IXE = 1`
(bit 12), outside streaming mode, the chain `processException Underflow; processException Inexact` (the `Prog` form
of `FPProcessException`, `processException_run`) first sets `FPSR.UFC` and then runs the FP trap program
`takeFP Inexact`, from a state whose FPSR differs from the start (when `UFC` was clear). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.ScalarFP IsaWitness.Std.SimdAccess
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- **Flag, then trap.** -/
theorem fpFlagThenTrap (fpcr : BitVec 64) (k : Prog) (s : State)
    (hU : fpcr.getLsbD 11 = false) (hX : fpcr.getLsbD 12 = true) (hS : streaming s.regs = false) :
    ∃ t : State, t.regs = setCumulative .FPExc_Underflow s.regs ∧
      (processException .FPExc_Underflow fpcr (processException .FPExc_Inexact fpcr k)).run s =
        (takeFP .FPExc_Inexact).run t := by
  have e1 : trapEnabled .FPExc_Underflow fpcr = false := by rw [trapEnabled_bit]; exact hU
  have e2 : trapEnabled .FPExc_Inexact fpcr = true := by rw [trapEnabled_bit]; exact hX
  refine ⟨bumpState 890 { bumpState 890 s with regs := setCumulative .FPExc_Underflow (bumpState 890 s).regs },
    rfl, ?_⟩
  simp only [processException, exceptionGate, e1, e2, Bool.false_eq_true, ↓reduceIte, setFlag,
    Prog.run_bump, Prog.run_setRegs, testRegs, Prog.run_test]
  have hS' : streaming (bumpState 890 { bumpState 890 s with
      regs := setCumulative .FPExc_Underflow (bumpState 890 s).regs }).regs = false := hS
  simp only [hS', Bool.false_eq_true, ↓reduceIte]

/-- The flag write changes FPSR (from a clear FPSR). -/
theorem fpFlag_changes (r : Regs) (h : r.FPSR = 0#64) :
    (setCumulative .FPExc_Underflow r).FPSR ≠ r.FPSR := by
  show BitVec.update r.FPSR (cumulativeBit .FPExc_Underflow) (Bit 1#1) ≠ r.FPSR
  rw [h]
  decide

end
end IsaWitness.Std.Cycle.Proof
