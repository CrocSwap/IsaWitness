/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpMoveProgramOutcome
public import IsaWitness.Chip.GB10.ReleaseSystemOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpProgramOutcome
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpMoveNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpEffectOutcome
import IsaWitness.Chip.GB10.ReleaseBtiOutcome
import all IsaWitness.Chip.Discharge
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpRoundedNoME

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.ScalarFP IsaWitness.Std.UserView.Decode.ScalarFpSafety
open IsaWitness.Chip IsaWitness.Std.SimdAccess

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

theorem gb10_fmov_outcome {real : Type} [SailReal real]
    (x : Fmov.Fields) (s : State) (ready : UserReady Fmov.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fmov.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fmov.form.seeIndex s.regs}
  have phaseT : CycleExecReady t := cycleExecReady_see s Fmov.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := matched
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have source := Fmov.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_outcome (Fmov.encode x) s phase (Fmov.body bti x) t source
  apply formatDecode_outcome x.ftype (Fmov.valid bti · x) (Fmov.invalid bti) t
  · intro fmt
    apply decoderOutcome_of_eq (BtiStep.run_bumps [4108] _ t)
    let u := bumpState 4108 t
    have phaseU : CycleExecReady u := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs (s := t) (t := u) rfl phaseT
    apply gb10_eodProgram_outcome bti _ u phaseU encT matchedT
    intro _
    exact fmovCheck_outcome fmt (Fmov.dst x) (Fmov.src x) u cfg (gb10_fpAccessOutcome u cfg phaseU encT matchedT)
  · exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)


theorem gb10_fcsel_outcome {real : Type} [SailReal real]
    (x : Fcsel.Fields) (s : State) (ready : UserReady Fcsel.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fcsel.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fcsel.form.seeIndex s.regs}
  have phaseT : CycleExecReady t := cycleExecReady_see s Fcsel.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := matched
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have source := Fcsel.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_outcome (Fcsel.encode x) s phase (Fcsel.body bti x) t source
  apply formatDecode_outcome x.ftype (Fcsel.valid bti · x) (Fcsel.invalid bti) t
  · intro fmt
    apply gb10_eodProgram_outcome bti _ t phaseT encT matchedT
    intro _
    exact moveCheck_outcome fmt (Fcsel.dst x) (Fcsel.source x) t cfg (gb10_fpAccessOutcome t cfg phaseT encT matchedT)
  · exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)


theorem gb10_fmovImm_outcome {real : Type} [SailReal real]
    (x : FmovImm.Fields) (s : State) (ready : UserReady FmovImm.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (FmovImm.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set FmovImm.form.seeIndex s.regs}
  have phaseT : CycleExecReady t := cycleExecReady_see s FmovImm.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := matched
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have source := FmovImm.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_outcome (FmovImm.encode x) s phase (FmovImm.body bti x) t source
  apply formatDecode_outcome x.ftype (FmovImm.valid bti · x) (FmovImm.invalid bti) t
  · intro fmt
    apply gb10_eodProgram_outcome bti _ t phaseT encT matchedT
    intro _
    exact moveCheck_outcome fmt (FmovImm.dst x) (FmovImm.source x) t cfg (gb10_fpAccessOutcome t cfg phaseT encT matchedT)
  · exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)


theorem gb10_fmovGen_outcome {real : Type} [SailReal real] [SailReal.Laws real]
    (x : FmovGen.Fields) (s : State) (ready : UserReady FmovGen.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (FmovGen.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set FmovGen.form.seeIndex s.regs}
  let t := BtiStep.bumpsState FmovGen.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (FmovGen.encode x) : SailM Unit) s =
      (FmovGen.tail bti x).run t := by
    rw [(FmovGen.binding x).dispatch real _ s (BtiStep.ready_see FmovGen.form s ready)]
    have runBody := FmovGen.decode_run real bti x decoded rfl (ReadyBtiStep.preparedConfig ready _ [])
    rw [FmovGen.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply decodeProgram_outcome (FmovGen.encode x) s phase _ t dispatch
  have regT : t.regs = decoded.regs := BtiStep.bumpsState_regs _ _
  have phaseT : CycleExecReady t := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs regT
    (cycleExecReady_see s FmovGen.form.seeIndex phase)
  have encT : ThisInstrA64 t.regs := regT ▸ thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := regT ▸ matched
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ FmovGen.sites
  have access := gb10_fpAccessOutcome t cfg phaseT encT matchedT
  have accept (kind : FmovGen.Kind) : DecoderOutcome (FmovGen.valid bti kind x).run t :=
    gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ =>
      fmovGenProgram_outcome kind (x.o == 1#1) x.rd x.rn t cfg access)
  have reject : DecoderOutcome (FmovGen.invalid bti).run t :=
    gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)
  let kind := if x.sf == 1#1 then FmovGen.Kind.halfX else FmovGen.Kind.halfW
  let half := testRegs (fun r => featureAt r .FEAT_FP16) (FmovGen.valid bti kind x) (FmovGen.invalid bti)
  have halfChecked : DecoderOutcome half.run t := by
    cases h : featureAt t.regs .FEAT_FP16
    · have exactRun : half.run t = (FmovGen.invalid bti).run t := by
        simp only [half, testRegs, Prog.run_test, h, Bool.false_eq_true, ↓reduceIte]
      exact decoderOutcome_of_eq exactRun reject
    · have exactRun : half.run t = (FmovGen.valid bti kind x).run t := by
        simp only [half, testRegs, Prog.run_test, h, ↓reduceIte]
      exact decoderOutcome_of_eq exactRun (accept kind)
  unfold FmovGen.tail
  repeat' first | exact halfChecked | exact accept _ | exact reject | (split)



end IsaWitness.Chip.GB10
end
