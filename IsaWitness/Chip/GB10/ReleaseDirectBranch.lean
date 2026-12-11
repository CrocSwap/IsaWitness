/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDecodeOutcome
public import IsaWitness.Chip.GB10.BranchDecodeLiveness
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.BranchBodyReady
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.BranchCycleReady
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoSError

import all IsaWitness.Std.Forms.Branch.BCond
import all IsaWitness.Std.Forms.Branch.CBZ
import all IsaWitness.Std.UserView.Decode.Forms.Internal.BranchNoME

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Branch
open IsaWitness.Std.SimdAccess
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

theorem gb10_ordinaryBranch_selected {F real : Type} [SailReal real] {Extra : State → Prop}
    {form : Form} {encode : F → BitVec 32} {body : F → SailM Unit}
    {sites : List Nat}
    (dispatch : RangedBtiStep.DecodeEq encode body form sites)
    (ordinary : ∀ x s, ReadyBtiStep.ExecutionConfig s.regs → CycleExecReady s → MatchesChipFull gb10 s.regs →
      ∃ t, body x s = .ok () t ∧ CycleExecReady t)
    (x : F) (s : State) (phase : CycleExecReady s) (ready : UserReady form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      ∀ t, body x after = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  dsimp only
  rw [← word]
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig after.regs := ReadyBtiStep.preparedConfig ready _ sites
  have seeReady := cycleExecReady_see s form.seeIndex phase
  have afterReady := cycleExecReady_sameRegs (BtiStep.bumpsState_regs sites _) seeReady
  have chipAfter : MatchesChipFull gb10 after.regs := by
    rw [BtiStep.bumpsState_regs]
    exact chip
  obtain ⟨t, actual, readyFinal⟩ := ordinary x after cfg afterReady chipAfter
  have outcome := cycleDecodeOutcome_of_ok (I := fun t => CycleExecReady t ∧ Extra t)
    (E := CycleEpilogueReady) actual ⟨readyFinal, extra _ actual⟩
  have before := ((cycleExecReady_iff s).1 phase).1
  have decoded := dispatch real x s.regs._PC.toNat s ready
  refine ⟨noSError_a64_bti_at (body := body) (sites := sites) x s ready before.off before.btt decoded
      (fun _ => ⟨outcome.1, outcome.2.1⟩), ?_⟩
  exact gb10_cycleOutcome_of_bti_at (form := form) (sites := sites) x s before.off decoded latch chip
    seeReady outcome.2

/-- The direct branch's actual next-PC state retains execution readiness.
A taken BTI exception carries epilogue readiness and both paths exclude SError. -/
theorem gb10_b_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : BitVec 26) (s : State) (phase : CycleExecReady s) (ready : UserReady B.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : B.encode x = Register.«__ThisInstr».get s.regs)
    (extra : ∀ t, B.body x {s with regs := Register.SEE.set B.form.seeIndex s.regs} = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  gb10_ordinaryBranch_selected B.decode_eq (fun x s cfg phase _ => b_body_ready x s cfg phase) x s phase ready latch chip word extra

theorem gb10_bcond_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : BCond.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady BCond.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : BCond.encode x = Register.«__ThisInstr».get s.regs)
    (extra : ∀ t, BCond.body x {s with regs := Register.SEE.set BCond.form.seeIndex s.regs} = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  apply gb10_ordinaryBranch_selected BCond.decode_eq ?_ x s phase ready latch chip word extra
  exact fun x s cfg phase _ => cond_body_ready x s cfg phase

theorem gb10_cbz_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : CBZ.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady CBZ.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : CBZ.encode x = Register.«__ThisInstr».get s.regs)
    (extra : ∀ t, CBZ.body x {s with regs := Register.SEE.set CBZ.form.seeIndex s.regs} = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  apply gb10_ordinaryBranch_selected CBZ.decode_eq ?_ x s phase ready latch chip word extra
  intro x s cfg phase _
  rw [CBZ.exec_eq x s cfg]
  exact compare_body_ready true x.sf x.Rt x.imm19 s cfg phase

theorem gb10_cbnz_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : CBNZ.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady CBNZ.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : CBNZ.encode x = Register.«__ThisInstr».get s.regs)
    (extra : ∀ t, CBNZ.body x {s with regs := Register.SEE.set CBNZ.form.seeIndex s.regs} = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  apply gb10_ordinaryBranch_selected CBNZ.decode_eq ?_ x s phase ready latch chip word extra
  intro x s cfg phase _
  rw [CBNZ.exec_eq x s cfg]
  exact compare_body_ready false x.sf x.Rt x.imm19 s cfg phase

theorem gb10_tbz_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : TBZ.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady TBZ.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : TBZ.encode x = Register.«__ThisInstr».get s.regs)
    (extra : ∀ t, TBZ.body x {s with regs := Register.SEE.set TBZ.form.seeIndex s.regs} = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  apply gb10_ordinaryBranch_selected TBZ.decode_eq ?_ x s phase ready latch chip word extra
  intro x s cfg phase _
  rw [TBZ.exec_eq x s cfg]
  exact bitTest_body_ready 0#1 x.b5 x.b40 x.Rt x.imm14 s cfg phase

theorem gb10_tbnz_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : TBNZ.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady TBNZ.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : TBNZ.encode x = Register.«__ThisInstr».get s.regs)
    (extra : ∀ t, TBNZ.body x {s with regs := Register.SEE.set TBNZ.form.seeIndex s.regs} = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  apply gb10_ordinaryBranch_selected TBNZ.decode_eq ?_ x s phase ready latch chip word extra
  intro x s cfg phase _
  rw [TBNZ.exec_eq x s cfg]
  exact bitTest_body_ready 1#1 x.b5 x.b40 x.Rt x.imm14 s cfg phase

/-- The actual BL decoder carries normal readiness after its branch and epilogue readiness after BTI. -/
theorem gb10_bl_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : BitVec 26) (s : State) (phase : CycleExecReady s) (ready : UserReady BL.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : BL.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set BL.form.seeIndex s.regs}
      ∀ t, BL.body x after = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  gb10_ordinaryBranch_selected BL.decode_eq
    (fun x s cfg phase matched => bl_body_ready x s cfg phase (gb10_no_gcs matched)) x s phase ready latch chip word extra

end IsaWitness.Chip.GB10
end
