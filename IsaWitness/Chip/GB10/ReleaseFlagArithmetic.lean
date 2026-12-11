/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseMaskArithmetic
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.NzcvCycleReady

import all IsaWitness.Chip.GB10.ReleaseStackArithmetic
import all IsaWitness.Std.Forms.AddSubCarry.Core
import all IsaWitness.Std.Forms.AddSubExtend.Core
import all IsaWitness.Std.Forms.LogicalShift.Core
import all IsaWitness.Std.Forms.LogicalImm.Core
import all IsaWitness.Std.Forms.Conditional.Core

public import IsaWitness.Std.Forms.AddSubImm.Adds
public import IsaWitness.Std.Forms.AddSubImm.Subs
public import IsaWitness.Std.Forms.AddSubShift.Adds
public import IsaWitness.Std.Forms.AddSubShift.Subs
public import IsaWitness.Std.Forms.AddSubExtend.Subs
public import IsaWitness.Std.Forms.AddSubCarry.Adcs
public import IsaWitness.Std.Forms.AddSubCarry.Sbcs
public import IsaWitness.Std.Forms.LogicalShift.Ands
public import IsaWitness.Std.Forms.LogicalShift.Bics
public import IsaWitness.Std.Forms.LogicalImm.Ands
public import IsaWitness.Std.Forms.Conditional.CcmpImm
public import IsaWitness.Std.Forms.Conditional.CcmpReg
public import IsaWitness.Std.Forms.Conditional.CcmnImm

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

private def FlagProgram (p : Prog) : Prop :=
  ∀ s, CycleExecReady s →
    (∃ t, p.run s = .ok () t ∧ CycleExecReady t) ∨
      p.run s = .error (.User (.Error_Undefined ())) s

private theorem flagProgram_undefined :
    FlagProgram (.raise (fun _ => .Error_Undefined ())) :=
  fun _ _ => Or.inr rfl

private theorem flagProgram_write (sites : List Nat) (dst : BitVec 5) (update : Regs → Regs)
    (frame : Footprint.Frames ([Loc.nzcv] ++ GprResult.footprint dst) update) :
    FlagProgram (BtiStep.bumps sites
      (.setRegs (fun _ => update) ([Loc.nzcv] ++ GprResult.footprint dst) (fun _ => frame) .done)) := by
  intro s phase
  let after := BtiStep.bumpsState sites s
  have afterReady : CycleExecReady after := cycleExecReady_sameRegs (BtiStep.bumpsState_regs sites s) phase
  have safe : ∀ l ∈ [Loc.nzcv] ++ GprResult.footprint dst, l = .nzcv ∨ l = .bInt .SEE ∨ ∃ d, l = .gpr d := by
    intro l member
    unfold GprResult.footprint at member
    split at member <;> simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.mem_nil_iff, or_false] at member
    · exact member.elim Or.inl (fun h => Or.inr (Or.inr ⟨_, h⟩))
    · exact Or.inl member
  have distinct : ([Loc.nzcv] ++ GprResult.footprint dst).Pairwise
      (fun l l' => LocAlg.overlap l l' = false) := by
    unfold GprResult.footprint
    split <;> simp [LocAlg.overlap]
  exact Or.inl ⟨{after with regs := update after.regs}, by rw [BtiStep.run_bumps]; rfl,
    cycleExecReady_nzcvFrames _ after update afterReady safe distinct frame⟩

private theorem flagBodyOutcome {F : Type} {Extra : State → Prop} {body : F → SailM Unit}
    {spec : BtiStep.ExecSpec F}
    (modeled : BtiStep.ExecEq body spec) (shape : ∀ x, FlagProgram (spec.prog x))
    (x : F) (s : State) (phase : CycleExecReady s) (extra : Extra s)
    (extraAfter : ∀ t, body x s = .ok () t → Extra t) :
    AvoidsSErrorAt (body x) s ∧ NoSee (body x s) ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (body x s) := by
  have source := modeled x s ((cycleExecReady_iff s).1 phase).1.user.el0
  rcases shape x s phase with ⟨t, ordinary, tReady⟩ | rejected
  · have done := source.trans ordinary
    exact cycleDecodeOutcome_of_ok done ⟨tReady, extraAfter t done⟩
  · exact cycleDecodeOutcome_of_undefined (source.trans rejected) ⟨phase, extra⟩

open Forms.AddSubImm in
private theorem immFlagProgram (sub : Bool) (x : Fields) :
    FlagProgram (execProg true sub x) := by
  exact flagProgram_write [3921, 3922, 3923] x.Rd _ (result_frames true sub x)

open Forms.AddSubShift in
private theorem shiftedFlagProgram (sub : Bool) (x : Fields) :
    FlagProgram (execProg true sub x) := by
  unfold execProg
  split
  · exact flagProgram_undefined
  · exact flagProgram_write [3918, 3919, 3920] x.Rd _ (result_frames true sub x)

open Forms.AddSubCarry in
private theorem carryFlagProgram (sub : Bool) (x : Operands) :
    FlagProgram (execProg true sub x) :=
  flagProgram_write drawSites x.Rd _ (resultFrames true sub x)

open Forms.AddSubExtend in
private theorem extendFlagProgram (sub : Bool) (x : Operands) :
    FlagProgram (execProg true sub x) := by
  unfold execProg
  split
  · exact flagProgram_undefined
  · exact flagProgram_write sites x.Rd _ (frames true sub x)

open Forms.LogicalShift in
private theorem logicalShiftFlagProgram (invert : Bool) (x : Operands) :
    FlagProgram (execProg .LogicalOp_AND invert true x) := by
  unfold execProg
  split
  · exact flagProgram_undefined
  · exact flagProgram_write sites x.Rd _ (frames .LogicalOp_AND invert true x)

open Forms.LogicalImm in
private theorem logicalImmFlagProgram (x : Forms.MaskImmediate.Fields) :
    FlagProgram (execProg .LogicalOp_AND true x) := by
  unfold execProg
  split
  · exact flagProgram_undefined
  · split
    · exact flagProgram_undefined
    · exact flagProgram_write [3943] x.Rd _ (resultFrames .LogicalOp_AND true x.Rd x.Rn _)

open Forms.Conditional in
private theorem compareFlagProgram (op : Operation) (x : Operands)
    (flags : ∀ taken r, ∃ v, update op taken x r = Forms.AddSubImm.setNZCV v r) :
    FlagProgram (execProg op x) := by
  intro s phase
  let after := BtiStep.bumpsState (drawSites op) s
  have afterReady : CycleExecReady after := cycleExecReady_sameRegs (BtiStep.bumpsState_regs _ s) phase
  have idle := ((cycleExecReady_iff after).1 afterReady).1.off.speIdle
  have readyBranch (taken : Bool) :
      ∃ t, (branchProg op taken x).run after = .ok () t ∧ CycleExecReady t := by
    obtain ⟨v, write⟩ := flags taken after.regs
    let final := {after with regs := update op taken x after.regs}
    have sampledOff : Register.SPESampleInFlight.get (update op taken x after.regs) = false := by
      rw [write]
      exact idle
    have ready : CycleExecReady final := by
      change CycleExecReady {after with regs := update op taken x after.regs}
      rw [write]
      exact cycleExecReady_nzcv after v afterReady
    refine ⟨final, ?_, ready⟩
    simp only [branchProg, Prog.run_setRegs, sampleProg, Prog.run_test, sampledOff,
      Bool.false_eq_true, ↓reduceIte, Prog.run_done, final]
  apply Or.inl
  rw [execProg, BtiStep.run_bumps, Prog.run_test]
  split
  · exact readyBranch true
  · exact readyBranch false


theorem gb10_addsImm_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.AddSubImm.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.AddSubImm.Adds.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.AddSubImm.Adds.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3925] {s with regs := Register.SEE.set Forms.AddSubImm.Adds.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.AddSubImm.execBody true false x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.AddSubImm.Adds.decode_eq
    (flagBodyOutcome (Forms.AddSubImm.execSpec_eq true false) (immFlagProgram false)) x s phase ready latch chip word extra

theorem gb10_subsImm_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.AddSubImm.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.AddSubImm.Subs.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.AddSubImm.Subs.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3927] {s with regs := Register.SEE.set Forms.AddSubImm.Subs.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.AddSubImm.execBody true true x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.AddSubImm.Subs.decode_eq
    (flagBodyOutcome (Forms.AddSubImm.execSpec_eq true true) (immFlagProgram true)) x s phase ready latch chip word extra

theorem gb10_addsShift_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.AddSubShift.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.AddSubShift.Adds.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.AddSubShift.Adds.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubShift.Adds.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.AddSubShift.execBody true false x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.AddSubShift.Adds.decode_eq
    (flagBodyOutcome (Forms.AddSubShift.execSpec_eq true false) (shiftedFlagProgram false)) x s phase ready latch chip word extra

theorem gb10_subsShift_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.AddSubShift.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.AddSubShift.Subs.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.AddSubShift.Subs.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubShift.Subs.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.AddSubShift.execBody true true x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.AddSubShift.Subs.decode_eq
    (flagBodyOutcome (Forms.AddSubShift.execSpec_eq true true) (shiftedFlagProgram true)) x s phase ready latch chip word extra

theorem gb10_subsExtend_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.AddSubExtend.Subs.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.AddSubExtend.Subs.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.AddSubExtend.Subs.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubExtend.Subs.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.AddSubExtend.body true true (Forms.AddSubExtend.Subs.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.AddSubExtend.Subs.decode_eq
    (flagBodyOutcome (Forms.AddSubExtend.exec_eq true true Forms.AddSubExtend.Subs.operands) (fun x => extendFlagProgram true (Forms.AddSubExtend.Subs.operands x))) x s phase ready latch chip word extra

theorem gb10_adcs_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.AddSubCarry.Adcs.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.AddSubCarry.Adcs.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.AddSubCarry.Adcs.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubCarry.Adcs.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.AddSubCarry.body true false (Forms.AddSubCarry.Adcs.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.AddSubCarry.Adcs.decode_eq
    (flagBodyOutcome (Forms.AddSubCarry.exec_eq true false Forms.AddSubCarry.Adcs.operands) (fun x => carryFlagProgram false (Forms.AddSubCarry.Adcs.operands x))) x s phase ready latch chip word extra

theorem gb10_sbcs_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.AddSubCarry.Sbcs.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.AddSubCarry.Sbcs.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.AddSubCarry.Sbcs.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubCarry.Sbcs.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.AddSubCarry.body true true (Forms.AddSubCarry.Sbcs.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.AddSubCarry.Sbcs.decode_eq
    (flagBodyOutcome (Forms.AddSubCarry.exec_eq true true Forms.AddSubCarry.Sbcs.operands) (fun x => carryFlagProgram true (Forms.AddSubCarry.Sbcs.operands x))) x s phase ready latch chip word extra

theorem gb10_andsShift_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.LogicalShift.Ands.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.LogicalShift.Ands.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.LogicalShift.Ands.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3960, 3961] {s with regs := Register.SEE.set Forms.LogicalShift.Ands.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.LogicalShift.body .LogicalOp_AND false true (Forms.LogicalShift.Ands.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.LogicalShift.Ands.decode_eq
    (flagBodyOutcome (Forms.LogicalShift.exec_eq .LogicalOp_AND false true Forms.LogicalShift.Ands.operands) (fun x => logicalShiftFlagProgram false (Forms.LogicalShift.Ands.operands x))) x s phase ready latch chip word extra

theorem gb10_bicsShift_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.LogicalShift.Bics.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.LogicalShift.Bics.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.LogicalShift.Bics.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3964, 3965] {s with regs := Register.SEE.set Forms.LogicalShift.Bics.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.LogicalShift.body .LogicalOp_AND true true (Forms.LogicalShift.Bics.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.LogicalShift.Bics.decode_eq
    (flagBodyOutcome (Forms.LogicalShift.exec_eq .LogicalOp_AND true true Forms.LogicalShift.Bics.operands) (fun x => logicalShiftFlagProgram true (Forms.LogicalShift.Bics.operands x))) x s phase ready latch chip word extra

theorem gb10_andsImm_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.MaskImmediate.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.LogicalImm.Ands.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.LogicalImm.Ands.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3947, 3948, 3949] {s with regs := Register.SEE.set Forms.LogicalImm.Ands.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.LogicalImm.execBody .LogicalOp_AND true x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  gb10_guardedDecode_selected Forms.LogicalImm.Ands.decode_eq
    (flagBodyOutcome (Forms.LogicalImm.exec_eq .LogicalOp_AND true) (logicalImmFlagProgram)) x s phase ready latch chip word extra

theorem gb10_ccmpImm_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.Conditional.CcmpImm.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.Conditional.CcmpImm.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.Conditional.CcmpImm.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.CcmpImm.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.Conditional.body (.compareImm true) (Forms.Conditional.CcmpImm.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.Conditional.CcmpImm.decode_eq
    (flagBodyOutcome (Forms.Conditional.exec_eq (.compareImm true) Forms.Conditional.CcmpImm.operands) (fun x => compareFlagProgram (.compareImm true) (Forms.Conditional.CcmpImm.operands x) (fun _ _ => ⟨_, rfl⟩))) x s phase ready latch chip word extra

theorem gb10_ccmpReg_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.Conditional.CcmpReg.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.Conditional.CcmpReg.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.Conditional.CcmpReg.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.CcmpReg.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.Conditional.body (.compareReg true) (Forms.Conditional.CcmpReg.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.Conditional.CcmpReg.decode_eq
    (flagBodyOutcome (Forms.Conditional.exec_eq (.compareReg true) Forms.Conditional.CcmpReg.operands) (fun x => compareFlagProgram (.compareReg true) (Forms.Conditional.CcmpReg.operands x) (fun _ _ => ⟨_, rfl⟩))) x s phase ready latch chip word extra

theorem gb10_ccmnImm_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.Conditional.CcmnImm.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.Conditional.CcmnImm.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.Conditional.CcmnImm.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.CcmnImm.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.Conditional.body (.compareImm false) (Forms.Conditional.CcmnImm.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.Conditional.CcmnImm.decode_eq
    (flagBodyOutcome (Forms.Conditional.exec_eq (.compareImm false) Forms.Conditional.CcmnImm.operands) (fun x => compareFlagProgram (.compareImm false) (Forms.Conditional.CcmnImm.operands x) (fun _ _ => ⟨_, rfl⟩))) x s phase ready latch chip word extra

end IsaWitness.Chip.GB10
end
