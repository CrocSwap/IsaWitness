/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.BranchNoMEWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Forms.System.Hint
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleHint
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.LeakKey
public import Sail.AbstractRealRat

/-! A successful reached-safe pair for the exact BTI-on HINT SEVL case on GB10 VHE. -/

namespace IsaWitness.Chip.GB10

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Forms.System
open IsaWitness.Chip IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000

private def sevlFields : Hint.witness.spec.Fields := ⟨0#4, 5#3, by decide +kernel⟩

private noncomputable def sevlCase : Case Hint.witness.spec.Fields :=
  Hint.witness.spec.cases[1]'(by decide +kernel)

private theorem sevlCase_mem : sevlCase ∈ Hint.witness.spec.cases :=
  List.getElem_mem (n := 1) _

private def privateByte : Nat := 0x80000400

private noncomputable def entryState (value : BitVec 8) : IsaWitness.Std.State :=
  let s := vheWitness (-1)
  {s with mem := s.mem.insert privateByte value}

private theorem sevlReady (value : BitVec 8) : UserReady Hint.form (entryState value) := by
  have base : UserReady Hint.form (vheWitness (-1)) :=
    (gb10_discharges_L1 (vheWitnessMatches (-1)) (vheWitnessMairReady (-1))).userReady
      Hint.form rfl rfl (by decide) (by intro _ floor; cases floor)
  cases base
  constructor <;> assumption

private theorem sevlCtx (value : BitVec 8) : sevlCase.ctx.Holds (entryState value).regs := by
  intro atom present
  have eq : atom = .feature .FEAT_BTI true := by
    change atom ∈ [Atom.feature .FEAT_BTI true] at present
    exact List.mem_singleton.mp present
  subst atom
  rfl

private noncomputable def sevlOut (value : BitVec 8) : IsaWitness.Std.State :=
  let s := entryState value
  let after := BtiStep.bumpsState [4018]
    {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}
  {after with regs := Register.EventRegister.set 1#1 after.regs}


private theorem sevlRun (value : BitVec 8) :
    (sevlCase.prog Rat sevlFields).run (entryState value) = .ok () (sevlOut value) := by
  rfl

private theorem sevlLow : LowEq (· = privateByte) (entryState 0#8) (entryState 1#8) := by
  refine ⟨(lowEq_refl (· = privateByte) (entryState 0#8)).regs, ?_, rfl⟩
  intro pa outside
  have away : (privateByte == pa) = false := beq_eq_false_iff_ne.mpr (Ne.symm outside)
  simp only [entryState, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, away, Bool.false_eq_true,
    ite_false]

private theorem sevlUndefSafe : ProgUndefSafe (sevlCase.prog Rat sevlFields) := by
  change ProgUndefSafe (BtiStep.decodePrefix Hint.form.seeIndex [4018]
    (EodCases.eodW true (Hint.callP .SystemHintOp_SEVL)))
  simp [BtiStep.decodePrefix, BtiStep.bumps, EodCases.eodW, EodCases.bteCall, Hint.callP, ProgUndefSafe]

/-- Both states satisfy the reached safety and paired-cycle hypotheses and differ in a private byte. -/
public theorem hint_sevl_pair_sample :
    ∃ c ∈ Hint.witness.spec.cases, ∃ (x : Hint.witness.spec.Fields) (s t a b : IsaWitness.Std.State),
      UserReady Hint.form s ∧ UserReady Hint.form t ∧ c.ctx.Holds s.regs ∧ c.ctx.Holds t.regs ∧
      s.mem.get? 0x80000400 ≠ t.mem.get? 0x80000400 ∧
      ProgSafeOn (· = s) (c.prog Rat x) ∧ ProgSafeOn (· = t) (c.prog Rat x) ∧
      LowEq (· = 0x80000400) s t ∧
      (c.prog Rat x).run s = .ok () a ∧ (c.prog Rat x).run t = .ok () b ∧
      a.regs._PC = b.regs._PC ∧ Register.EventRegister.get a.regs = 1#1 ∧
      eventDelta s a = [] ∧ eventDelta t b = [] := by
  refine ⟨sevlCase, sevlCase_mem, sevlFields, entryState 0#8, entryState 1#8, sevlOut 0#8, sevlOut 1#8,
    sevlReady _, sevlReady _, sevlCtx _, sevlCtx _, ?_,
    ProgSafeOn.of_ok sevlUndefSafe (sevlRun _), ProgSafeOn.of_ok sevlUndefSafe (sevlRun _),
    sevlLow, sevlRun _, sevlRun _, rfl, rfl, rfl, rfl⟩
  simp only [entryState, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  decide +kernel


end IsaWitness.Chip.GB10
