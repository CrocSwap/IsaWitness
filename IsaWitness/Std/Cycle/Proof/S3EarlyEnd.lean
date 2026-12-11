/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3EarlyEnd.Defs
import all IsaWitness.Std.Cycle.Proof.S3EarlyEnd.Defs
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3SyncEnd
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
public import IsaWitness.Std.Forms.System.Hint
public import IsaWitness.Std.Forms.Branch.GCSB
public import IsaWitness.Std.Forms.System.FeatureHints
public import IsaWitness.Std.Forms.System.TimedWaitBody
public import IsaWitness.Std.Kit.LoadStore.WbDecode
public import IsaWitness.Std.Kit.Memory.Internal.ExclStoreCU
public import IsaWitness.Std.Forms.SimdFpPair.Decode
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Proof.S3SyncEnd
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat

/-!
# S3 Early-End Retirement (`EndOfInstruction ()` at EL0)

Proves the early-end retirement obligation (`PartRetire.2`) for `Prog.raise (.Error_ExceptionTaken ())`
at EL0, and instantiates it for all 7 `Prog.raise (.Error_ExceptionTaken ())` sites in `Forms/` and `Kit/`:

1. `Forms.System.Hint.skipped` (unallocated & feature-disabled hints)
2. `Forms.Branch.GCSB.skipped` (`GCSB` when `FEAT_GCS = false`)
3. `Forms.System.FeatureHints.exec` (`CHKFEAT`/`ESB`/`CLRBHB`/`DGH`/`PSB`/`TSB` when feature disabled)
4. `Forms.System.TimedWaitBody.onHalt` (halted timed-wait skip branch)
5. `LdstKit.nopProg` (`WbDecode.lean`: `Constraint_NOP` on writeback overlap)
6. `LdstKit.ExclStoreCU.cuStep` (`.stop` branch on exclusive-store overlap)
7. `Forms.SimdFpPair.pairDecodeProg` (`.stop` branch on SIMD/FP pair overlap)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem earlyEndDone_iff (sMid : IsaWitness.Std.State) :
    EarlyEndDone sMid ↔
      ∃ t : IsaWitness.Std.State,
        userEnd sMid = .ok () t ∧ EndOfInstructionPost sMid t ∧ t.regs.PSTATE.EL = 0#2 ∧ EdscrOk t :=
  Iff.rfl

/-- Any state `u` satisfying `ExecW sX u` is at EL0 and satisfies `EarlyEndDone u`. -/
theorem earlyEndDone_of_execW {sX u : IsaWitness.Std.State} (h : ExecW sX u) :
    u.regs.PSTATE.EL = 0#2 ∧ EarlyEndDone u := by
  obtain ⟨hCER, hFrame, hKmc, hIT, _, _⟩ := execW_iff.1 h
  have hel0 : u.regs.PSTATE.EL = 0#2 := ((cycleExecReady_iff u).1 hCER).1.user.el0
  have hEp : CycleEpilogueReady u := UserView.exec_to_end hCER
  have hA64 : Register.__ThisInstrEnc.get u.regs = .__A64 := thisInstrA64_iff.1 hFrame.2
  obtain ⟨t, hSyncEnd, hEdEq⟩ := syncEnd_of_epilogueReady u hEp hIT (Or.inl hA64)
  have hEdU : EdscrOk u := by
    unfold EdscrOk
    rcases hKmc.edscrNonDebug with h1 | h1 <;> simp only [Atom.holds, beq_iff_eq] at h1
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
  have hEdT : EdscrOk t := by
    unfold EdscrOk at hEdU ⊢
    rw [hEdEq]
    exact hEdU
  have hFinalEL : t.regs.PSTATE.EL = 0#2 := hSyncEnd.2.1.elPreserved.trans hel0
  exact ⟨hel0, t, hSyncEnd.1, hSyncEnd.2.1, hFinalEL, hEdT⟩

/-- Any state `u` satisfying `ExecInvW W sX u` is at EL0 and satisfies `EarlyEndDone u`. -/
theorem earlyEndDone_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State} (h : ExecInvW W sX u) :
    u.regs.PSTATE.EL = 0#2 ∧ EarlyEndDone u :=
  earlyEndDone_of_execW h.1.1

/-- Any `Prog.raise (fun _ => .Error_ExceptionTaken ())` run from an `ExecW sX` state terminates at
the same EL0 state `u` and satisfies `EarlyEndDone u`. -/
theorem raise_taken_earlyEnd {sX u : IsaWitness.Std.State} (h : ExecW sX u) :
    (Prog.raise (fun _ => .Error_ExceptionTaken ())).run u = .error (.User (.Error_ExceptionTaken ())) u ∧
    u.regs.PSTATE.EL = 0#2 ∧ EarlyEndDone u :=
  ⟨rfl, earlyEndDone_of_execW h⟩

/-! ## All 7 `Prog.raise (.Error_ExceptionTaken ())` sites in `Forms/` and `Kit/` -/

/-- Site 1 (`Forms/System/Hint.lean`): `Hint.skipped`. -/
theorem hint_skipped_earlyEnd {sX u : IsaWitness.Std.State} (h : ExecW sX u) :
    Forms.System.Hint.skipped.run u = .error (.User (.Error_ExceptionTaken ())) u ∧
    u.regs.PSTATE.EL = 0#2 ∧ EarlyEndDone u :=
  raise_taken_earlyEnd h

/-- Site 2 (`Forms/Branch/GCSB.lean`): `GCSB.skipped`. -/
theorem gcsb_skipped_earlyEnd {sX u : IsaWitness.Std.State} (h : ExecW sX u) :
    Forms.Branch.GCSB.skipped.run u = .error (.User (.Error_ExceptionTaken ())) u ∧
    u.regs.PSTATE.EL = 0#2 ∧ EarlyEndDone u :=
  raise_taken_earlyEnd h

/-- Site 3 (`Forms/System/FeatureHints.lean`): `FeatureHints.exec` when the feature is disabled. -/
theorem featureHints_earlyEnd (f : Feature) (op : Option SystemHintOp) {sX u : IsaWitness.Std.State}
    (h : ExecW sX u) (hOff : featureAt u.regs f = false) :
    ((Forms.System.FeatureHints.exec f op).prog ()).run u = .error (.User (.Error_ExceptionTaken ())) u ∧
    u.regs.PSTATE.EL = 0#2 ∧ EarlyEndDone u := by
  refine ⟨?_, earlyEndDone_of_execW h⟩
  simp only [Forms.System.FeatureHints.exec, Prog.run_test, hOff, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]

/-- Site 4 (`Forms/System/TimedWaitBody.lean`): `TimedWaitBody.onHalt` skip branch (`choose 514 .bool` draws `true`). -/
theorem timedWait_onHalt_earlyEnd (interrupt : Bool) (timeout : BitVec 64) {sX u u' : IsaWitness.Std.State}
    (h : ExecW sX u)
    (hDraw : Undef.bool.run (nextLabel 514 u) (bumpState 514 u) = .ok true u')
    (hSame : u'.regs = u.regs ∧ u'.mem = u.mem ∧ u'.tags = u.tags) :
    (Forms.System.TimedWaitBody.onHalt interrupt timeout).run u = .error (.User (.Error_ExceptionTaken ())) u' ∧
    u'.regs.PSTATE.EL = 0#2 ∧ EarlyEndDone u' := by
  refine ⟨?_, earlyEndDone_of_execW (execW_same hSame.1 hSame.2.1 hSame.2.2 h)⟩
  simp only [Forms.System.TimedWaitBody.onHalt, Prog.run_choose, hDraw, ↓reduceIte, Prog.run_raise]

/-- Site 5 (`Kit/LoadStore/WbDecode.lean`): `LdstKit.nopProg` (`Constraint_NOP`). -/
theorem wbDecode_nopProg_earlyEnd {sX u : IsaWitness.Std.State} (h : ExecW sX u) :
    LdstKit.nopProg.run u = .error (.User (.Error_ExceptionTaken ())) u ∧
    u.regs.PSTATE.EL = 0#2 ∧ EarlyEndDone u :=
  raise_taken_earlyEnd h

/-- Site 6 (`Kit/LoadStore/ExclStoreCU.lean`): `ExclStoreCU.cuStep` `.stop` branch (non-BTI). -/
theorem exclStoreCU_stop_earlyEnd (site : Nat) (k : Bool → Prog) {sX u u' : IsaWitness.Std.State}
    (h : ExecW sX u) (rank : Int)
    (hDraw : (Undef.range 0 2).run (nextLabel site u) (bumpState site u) = .ok rank u')
    (hSame : u'.regs = u.regs ∧ u'.mem = u.mem ∧ u'.tags = u.tags)
    (hStop : LdstKit.pairAction rank = .stop) :
    (LdstKit.ExclStoreCU.cuStep site true false k).run u = .error (.User (.Error_ExceptionTaken ())) u' ∧
    u'.regs.PSTATE.EL = 0#2 ∧ EarlyEndDone u' := by
  refine ⟨?_, earlyEndDone_of_execW (execW_same hSame.1 hSame.2.1 hSame.2.2 h)⟩
  simp only [LdstKit.ExclStoreCU.cuStep, ↓reduceIte, Prog.run_choose, hDraw, hStop, EodCases.eodW,
    Bool.false_eq_true, Prog.run_raise]

/-- Site 7 (`Forms/SimdFpPair/Decode.lean`): `SimdFpPair.pairDecodeProg` `.stop` branch (non-BTI). -/
theorem simdFpPair_stop_earlyEnd (mode : LdstKit.VectorPairAddressing)
    (rn rt : BitVec 5) (imm : BitVec 7) (opc : BitVec 2) (sz : LdstKit.VectorPairSize)
    (hSz : Forms.SimdFpPair.pairSize opc = some sz)
    {sX u u' : IsaWitness.Std.State} (h : ExecW sX u)
    (rank : Int)
    (hDraw : (Undef.range 0 2).run (nextLabel 1197 u) (bumpState 1197 u) = .ok rank u')
    (hSame : u'.regs = u.regs ∧ u'.mem = u.mem ∧ u'.tags = u.tags)
    (hStop : LdstKit.pairAction rank = .stop) :
    (Forms.SimdFpPair.pairDecodeProg mode rn rt rt imm opc false).run u =
      .error (.User (.Error_ExceptionTaken ())) u' ∧
    u'.regs.PSTATE.EL = 0#2 ∧ EarlyEndDone u' := by
  refine ⟨?_, earlyEndDone_of_execW (execW_same hSame.1 hSame.2.1 hSame.2.2 h)⟩
  simp only [Forms.SimdFpPair.pairDecodeProg, hSz, LdstKit.pairOverlap,
    Forms.SimdFpPair.duplicates, beq_self_eq_true, ↓reduceIte, Prog.run_choose, hDraw, hStop,
    EodCases.eodW, Bool.false_eq_true, Prog.run_raise]

/-! ## Non-vacuous witness -/

/-- Non-vacuous witness exercising `hint_skipped_earlyEnd` on `execInv_pilot`: `Hint.skipped` raises
`.Error_ExceptionTaken ()` at EL0 and `userEnd` finishes with `EndOfInstructionPost`, EL0, and `EdscrOk`. -/
theorem s3_earlyEnd_sat :
    ∃ sX t : IsaWitness.Std.State,
      Forms.System.Hint.skipped.run sX = .error (.User (.Error_ExceptionTaken ())) sX ∧
      sX.regs.PSTATE.EL = 0#2 ∧
      userEnd sX = .ok () t ∧ EndOfInstructionPost sX t ∧ t.regs.PSTATE.EL = 0#2 ∧ EdscrOk t := by
  obtain ⟨sX, hExec⟩ := execInv_pilot
  obtain ⟨hRun, hel0, t, hend, hpost, hfinal, hed⟩ := hint_skipped_earlyEnd hExec.1
  exact ⟨sX, t, hRun, hel0, hend, hpost, hfinal, hed⟩


end

end IsaWitness.Std.Cycle.Proof
