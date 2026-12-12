/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FpTrapNegative
public import IsaWitness.Std.Cycle.Proof.FpTrapExit
public import IsaWitness.Std.Cycle.Proof.TakenRegsFP
public import IsaWitness.Std.Cycle.Proof.S3Exact
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Proof.TakenRegsFPDefs
import all IsaWitness.Std.Forms.ScalarFP.Exception.Defs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

/-! # D387 negative control, layer 2: exact projRegs fails on the FP-trap exit; `ProjEndFP` holds

From an execute state `s` (`ExecInvW W sX s`, FPSR in the pairwise-disjoint footprint `W`) with FPSR clear,
`FPCR.UFE = 0`, `FPCR.IXE = 1`, outside streaming mode, the chain `processException Underflow; processException
Inexact` (what `FPRound` runs on a tiny inexact result) ends in a taken exception whose user projection differs from
the start (FPSR gained UFC), so the exact relation `projRegs out = projRegs s` fails; the D387 relation `ProjEndFP s
out` holds (EC `0x2C`, cumulative-flag-only change). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Forms.ScalarFP IsaWitness.Std.SimdAccess
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

private theorem fpsr_data2 : ∀ l ∈ ([.field .FPSR] : Footprint), l ∈ s3DataLocs := by
  rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel

private theorem fpsr_notEntry2 :
    ∀ e ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ ([.field .FPSR] : Footprint), UserView.LocAlg.overlap e l = false := by
  rw [Exception.Iesb.entryReadLocs_eq]; decide +kernel

/-- `fpFlagThenTrap` with the explicit trap state. -/
theorem fpFlagThenTrap_at (fpcr : BitVec 64) (k : Prog) (s : State)
    (hU : fpcr.getLsbD 11 = false) (hX : fpcr.getLsbD 12 = true) (hS : streaming s.regs = false) :
    (processException .FPExc_Underflow fpcr (processException .FPExc_Inexact fpcr k)).run s =
      (takeFP .FPExc_Inexact).run
        (bumpState 890 { bumpState 890 s with regs := setCumulative .FPExc_Underflow (bumpState 890 s).regs }) := by
  have e1 : trapEnabled .FPExc_Underflow fpcr = false := by rw [trapEnabled_bit]; exact hU
  have e2 : trapEnabled .FPExc_Inexact fpcr = true := by rw [trapEnabled_bit]; exact hX
  simp only [processException, exceptionGate, e1, e2, Bool.false_eq_true, ↓reduceIte, setFlag,
    Prog.run_bump, Prog.run_setRegs, testRegs, Prog.run_test]
  have hS' : streaming (bumpState 890 { bumpState 890 s with
      regs := setCumulative .FPExc_Underflow (bumpState 890 s).regs }).regs = false := hS
  simp only [hS', Bool.false_eq_true, ↓reduceIte]

/-- **The FP-trap negative control.** -/
theorem fpChain_negative {W : Footprint} {sX s : State} (hI : ExecInvW W sX s) (hWd : W.Pairwise Exception.Disj)
    (hF : Loc.field .FPSR ∈ W) (fpcr : BitVec 64) (hU : fpcr.getLsbD 11 = false) (hX : fpcr.getLsbD 12 = true)
    (hS : streaming s.regs = false) (h0 : s.regs.FPSR = 0#64) (k : Prog) :
    ∃ out, (processException .FPExc_Underflow fpcr (processException .FPExc_Inexact fpcr k)).run s =
        .error (.User (.Error_ExceptionTaken ())) out ∧
      projRegs out ≠ projRegs s ∧ ProjEndFP s out ∧ TakenRegsFP s out := by
  let t := bumpState 890 { bumpState 890 s with regs := setCumulative .FPExc_Underflow (bumpState 890 s).regs }
  have hrun := fpFlagThenTrap_at fpcr k s hU hX hS
  have ht : t.regs = setCumulative .FPExc_Underflow s.regs := rfl
  -- the state at the trap keeps the execute invariant
  have i1 : ExecInvW W sX (bumpState 890 s) := execInvW_same (s := s) (t := bumpState 890 s) rfl rfl rfl hI
  have i2 := execInvW_set W hWd (fun _ => setCumulative .FPExc_Underflow) [.field .FPSR]
    (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact hF) fpsr_data2 fpsr_notEntry2
    (fun _ => setCumulative_frames _) (bumpState 890 s) i1
  have i3 : ExecInvW W sX t :=
    execInvW_same (s := { bumpState 890 s with regs := setCumulative .FPExc_Underflow (bumpState 890 s).regs })
      (t := t) rfl rfl rfl i2
  have hE : ExecW sX t := (execInv_iff.1 (execInvW_iff.1 i3).1).1
  obtain ⟨out, ho, ep, fx, pr, -⟩ := takeFP_exit hE .FPExc_Inexact
  have hpt : projRegs out = { projRegs s with fpStatus := 8#64 } := by
    rw [pr]
    unfold projRegs
    rw [ht]
    simp only [setCumulative]
    congr 1
    show (BitVec.update s.regs.FPSR 3 (Bit 1#1)) = 8#64
    rw [h0]; decide
  have hne : projRegs out ≠ projRegs s := by
    intro e
    have := congrArg UserRegs.fpStatus e
    rw [hpt] at this
    simp only [projRegs] at this
    rw [h0] at this
    exact absurd this (by decide)
  have pfp : ProjEndFP s out := by
    refine Or.inr ⟨fx, ?_, ?_⟩
    · rw [hpt]
    · refine ⟨8#64, by decide, ?_⟩
      rw [hpt]
      show (8#64 : BitVec 64) = s.regs.FPSR ||| 8#64
      rw [h0]; decide
  refine ⟨out, hrun.trans ho, hne, pfp, fun _ => ⟨ep, pfp⟩⟩

end
end IsaWitness.Std.Cycle.Proof
