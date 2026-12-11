/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDecodeOutcome
public import IsaWitness.Chip.GB10.ScalarDecodeLiveness
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoSError

import all IsaWitness.Chip.GB10.ReleaseStackArithmetic
import all IsaWitness.Std.Forms.LogicalImm.Core
import all IsaWitness.Std.Forms.Bitfield.Core
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.MaskImmediate (Fields)
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

open Forms.LogicalImm in
private theorem logicalImmediate_result {Extra : State → Prop} (op : LogicalOp) (x : Fields)
    (s : State) (phase : CycleExecReady s) (extra : Extra s)
    (extraAfter : ∀ t, execBody op false x s = .ok () t → Extra t) :
    AvoidsSErrorAt (execBody op false x) s ∧ NoSee (execBody op false x s) ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (execBody op false x s) := by
  have modeled : execBody op false x s = (execProg op false x).run s :=
    exec_eq op false x s ((cycleExecReady_iff s).1 phase).1.user.el0
  by_cases wrong : wrongWidth x = true
  · have actual : execBody op false x s = .error (.User (.Error_Undefined ())) s := by
      rw [modeled]
      simp only [execProg, wrong, ↓reduceIte, Prog.run_raise]
    exact cycleDecodeOutcome_of_undefined actual ⟨phase, extra⟩
  cases m : masks x with
  | none =>
    have actual : execBody op false x s = .error (.User (.Error_Undefined ())) s := by
      rw [modeled]
      simp only [execProg, wrong, m, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
    exact cycleDecodeOutcome_of_undefined actual ⟨phase, extra⟩
  | some pair =>
    let after := bumpState 3943 s
    let t := {after with regs := resultRegs op false x.Rd x.Rn pair.1 after.regs}
    have actual : execBody op false x s = .ok () t := by
      rw [modeled]
      simp only [execProg, wrong, m]
      rfl
    have step := cycleExecReady_sameRegs (s := s) (t := after) rfl phase
    have finish : CycleExecReady t := writeDst_ready after x.Rd _ step
    exact cycleDecodeOutcome_of_ok actual ⟨finish, extraAfter t actual⟩

open Forms.Bitfield in
private theorem bitfield_result {Extra : State → Prop} (extend inzero : Bool) (x : Fields)
    (s : State) (phase : CycleExecReady s) (extra : Extra s)
    (extraAfter : ∀ t, execBody extend inzero x s = .ok () t → Extra t) :
    AvoidsSErrorAt (execBody extend inzero x) s ∧ NoSee (execBody extend inzero x s) ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (execBody extend inzero x s) := by
  have modeled : execBody extend inzero x s = (execProg extend inzero x).run s :=
    exec_eq extend inzero x s ((cycleExecReady_iff s).1 phase).1.user.el0
  by_cases wrong : wrongFields x = true
  · have actual : execBody extend inzero x s = .error (.User (.Error_Undefined ())) s := by
      rw [modeled]
      simp only [execProg, wrong, ↓reduceIte, Prog.run_raise]
    exact cycleDecodeOutcome_of_undefined actual ⟨phase, extra⟩
  cases m : masks x with
  | none =>
    have actual : execBody extend inzero x s = .error (.User (.Error_Undefined ())) s := by
      rw [modeled]
      simp only [execProg, wrong, m, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
    exact cycleDecodeOutcome_of_undefined actual ⟨phase, extra⟩
  | some pair =>
    let t := {s with regs := writeResult extend inzero x pair.1 pair.2 s.regs}
    have actual : execBody extend inzero x s = .ok () t := by
      rw [modeled]
      simp only [execProg, wrong, m]
      rfl
    have finish : CycleExecReady t := cycleExecReady_writeX64 s phase x.Rd _
    exact cycleDecodeOutcome_of_ok actual ⟨finish, extraAfter t actual⟩

/-- A checked pre-BTI rejection retains readiness for the cycle's Undefined
handler, while the accepted branch uses the ordinary BTI outcome adapter. -/
theorem gb10_guardedDecode_selected {F real : Type} [SailReal real] {Extra : State → Prop} {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat} {reject : F → Bool}
    (dispatch : GuardedBtiStep.DecodeEq encode body reject form.seeIndex sites)
    (ordinary : ∀ x s, CycleExecReady s → Extra s → (∀ t, body x s = .ok () t → Extra t) →
      AvoidsSErrorAt (body x) s ∧ NoSee (body x s) ∧
        CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (body x s))
    (x : F) (s : State) (phase : CycleExecReady s) (ready : UserReady form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      Extra after ∧ (∀ t, body x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  dsimp only
  rw [← word]
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  have before := ((cycleExecReady_iff s).1 phase).1
  have see := cycleExecReady_see s form.seeIndex phase
  have afterReady := cycleExecReady_sameRegs (BtiStep.bumpsState_regs sites _) see
  have decoded := dispatch real x s.regs._PC.toNat s (BtiStep.ready_see form s ready)
  cases rejected : reject x with
  | false =>
    have direct : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x) after := by
      simpa only [rejected, Bool.false_eq_true, ↓reduceIte] using decoded
    have result := ordinary x after afterReady extra.1 extra.2
    exact ⟨noSError_a64_bti_at (body := body) (sites := sites) x s ready before.off before.btt direct
        (fun _ => ⟨result.1, result.2.1⟩),
      gb10_cycleOutcome_of_bti_at (form := form) (sites := sites) x s before.off direct latch chip see result.2⟩
  | true =>
    have raw : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
        .error (.User (.Error_Undefined ())) after := by
      simpa only [rejected, ↓reduceIte, sailThrow, PreSail.sailThrow, EStateM.throw] using decoded
    have checked := cycleDecodeOutcome_of_undefined (I := fun t => CycleExecReady t ∧ Extra t)
      (E := CycleEpilogueReady) raw ⟨afterReady, extra.1⟩
    have routed := (decodeExecute_eq_of_noSee (encode x) s before.off checked.2.1).trans raw
    have result := cycleDecodeOutcome_of_undefined (I := fun t => CycleExecReady t ∧ Extra t)
      (E := CycleEpilogueReady) routed ⟨afterReady, extra.1⟩
    exact ⟨result.1, result.2.2⟩

theorem gb10_andImm_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Forms.LogicalImm.And.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.LogicalImm.And.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3944, 3945, 3946] {s with regs := Register.SEE.set Forms.LogicalImm.And.form.seeIndex s.regs}
      Extra after ∧
        (∀ t, Forms.LogicalImm.execBody .LogicalOp_AND false x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  gb10_guardedDecode_selected Forms.LogicalImm.And.decode_eq (logicalImmediate_result .LogicalOp_AND) x s phase ready latch chip word extra

theorem gb10_eorImm_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Forms.LogicalImm.Eor.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.LogicalImm.Eor.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3950, 3951, 3952] {s with regs := Register.SEE.set Forms.LogicalImm.Eor.form.seeIndex s.regs}
      Extra after ∧
        (∀ t, Forms.LogicalImm.execBody .LogicalOp_EOR false x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  gb10_guardedDecode_selected Forms.LogicalImm.Eor.decode_eq (logicalImmediate_result .LogicalOp_EOR) x s phase ready latch chip word extra

theorem gb10_orrImm_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Forms.LogicalImm.Orr.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.LogicalImm.Orr.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3953, 3954, 3955] {s with regs := Register.SEE.set Forms.LogicalImm.Orr.form.seeIndex s.regs}
      Extra after ∧
        (∀ t, Forms.LogicalImm.execBody .LogicalOp_ORR false x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  gb10_guardedDecode_selected Forms.LogicalImm.Orr.decode_eq (logicalImmediate_result .LogicalOp_ORR) x s phase ready latch chip word extra

theorem gb10_bfm_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Forms.Bitfield.Bfm.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.Bitfield.Bfm.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3977, 3978, 3979, 3980] {s with regs := Register.SEE.set Forms.Bitfield.Bfm.form.seeIndex s.regs}
      Extra after ∧
        (∀ t, Forms.Bitfield.execBody false false x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  gb10_guardedDecode_selected Forms.Bitfield.Bfm.decode_eq (bitfield_result false false) x s phase ready latch chip word extra

theorem gb10_sbfm_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Forms.Bitfield.Sbfm.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.Bitfield.Sbfm.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3981, 3982, 3983, 3984] {s with regs := Register.SEE.set Forms.Bitfield.Sbfm.form.seeIndex s.regs}
      Extra after ∧
        (∀ t, Forms.Bitfield.execBody true true x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  gb10_guardedDecode_selected Forms.Bitfield.Sbfm.decode_eq (bitfield_result true true) x s phase ready latch chip word extra

theorem gb10_ubfm_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Forms.Bitfield.Ubfm.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.Bitfield.Ubfm.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3985, 3986, 3987, 3988] {s with regs := Register.SEE.set Forms.Bitfield.Ubfm.form.seeIndex s.regs}
      Extra after ∧
        (∀ t, Forms.Bitfield.execBody false true x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  gb10_guardedDecode_selected Forms.Bitfield.Ubfm.decode_eq (bitfield_result false true) x s phase ready latch chip word extra

end IsaWitness.Chip.GB10
end
