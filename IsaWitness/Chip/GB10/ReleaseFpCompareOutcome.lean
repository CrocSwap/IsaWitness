/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpMoveProgramOutcome
public import IsaWitness.Chip.GB10.ReleaseFpArithmeticOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpCompareOutcome
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpEffectNoME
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

theorem gb10_fabs_outcome {real : Type} [SailReal real]
    (x : Fabs.Fields) (s : State) (ready : UserReady Fabs.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fabs.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fabs.form.seeIndex s.regs}
  have phaseT : CycleExecReady t := cycleExecReady_see s Fabs.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := matched
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have source := Fabs.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_outcome (Fabs.encode x) s phase (Fabs.body real bti x) t source
  apply formatDecode_outcome x.ftype (Fabs.valid real bti · x) (Fabs.invalid bti) t
  · intro fmt
    apply decoderOutcome_of_eq (BtiStep.run_bumps [4107] _ t)
    let u := bumpState 4107 t
    have phaseU : CycleExecReady u := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs (s := t) (t := u) rfl phaseT
    apply gb10_eodProgram_outcome bti _ u phaseU encT matchedT
    intro _
    exact calculation_outcome fmt (Fabs.dst x) (Fabs.dst x) (SimdReg.readV (Fabs.src x) fmt.bits)
      (Sign.value real false fmt) u cfg (gb10_fpAccessOutcome u cfg phaseU encT matchedT)
      gb10_scalarFpOutcomeEdges ⟨encT, matchedT⟩ (fun operands ctrl => sign_safe real false fmt operands ctrl)
  · exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)


theorem gb10_fneg_outcome {real : Type} [SailReal real]
    (x : Fneg.Fields) (s : State) (ready : UserReady Fneg.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fneg.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fneg.form.seeIndex s.regs}
  have phaseT : CycleExecReady t := cycleExecReady_see s Fneg.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := matched
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have source := Fneg.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_outcome (Fneg.encode x) s phase (Fneg.body real bti x) t source
  apply formatDecode_outcome x.ftype (Fneg.valid real bti · x) (Fneg.invalid bti) t
  · intro fmt
    apply decoderOutcome_of_eq (BtiStep.run_bumps [4109] _ t)
    let u := bumpState 4109 t
    have phaseU : CycleExecReady u := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs (s := t) (t := u) rfl phaseT
    apply gb10_eodProgram_outcome bti _ u phaseU encT matchedT
    intro _
    exact calculation_outcome fmt (Fneg.dst x) (Fneg.dst x) (SimdReg.readV (Fneg.src x) fmt.bits)
      (Sign.value real true fmt) u cfg (gb10_fpAccessOutcome u cfg phaseU encT matchedT)
      gb10_scalarFpOutcomeEdges ⟨encT, matchedT⟩ (fun operands ctrl => sign_safe real true fmt operands ctrl)
  · exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)


theorem gb10_fcmp_outcome {real : Type} [SailReal real]
    (x : Fcmp.Fields) (s : State) (ready : UserReady Fcmp.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fcmp.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fcmp.form.seeIndex s.regs}
  have phaseT : CycleExecReady t := cycleExecReady_see s Fcmp.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := matched
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have source := Fcmp.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_outcome (Fcmp.encode x) s phase (Fcmp.body real bti x) t source
  apply formatDecode_outcome x.ftype (Fcmp.valid real bti · x) (Fcmp.invalid bti) t
  · intro fmt
    apply gb10_eodProgram_outcome bti _ t phaseT encT matchedT
    intro _
    exact compareProgram_outcome (real := real) (Fcmp.selection x) fmt (Fcmp.srcN x) (Fcmp.srcM x) false
      t cfg (gb10_fpAccessOutcome t cfg phaseT encT matchedT) phaseT gb10_scalarFpOutcomeEdges ⟨encT, matchedT⟩
  · exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)


theorem gb10_fcmpe_outcome {real : Type} [SailReal real]
    (x : Fcmpe.Fields) (s : State) (ready : UserReady Fcmpe.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fcmpe.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fcmpe.form.seeIndex s.regs}
  have phaseT : CycleExecReady t := cycleExecReady_see s Fcmpe.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := matched
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have source := Fcmpe.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_outcome (Fcmpe.encode x) s phase (Fcmpe.body real bti x) t source
  apply formatDecode_outcome x.ftype (Fcmpe.valid real bti · x) (Fcmpe.invalid bti) t
  · intro fmt
    apply gb10_eodProgram_outcome bti _ t phaseT encT matchedT
    intro _
    exact compareProgram_outcome (real := real) (Fcmpe.selection x) fmt (Fcmpe.srcN x) (Fcmpe.srcM x) true
      t cfg (gb10_fpAccessOutcome t cfg phaseT encT matchedT) phaseT gb10_scalarFpOutcomeEdges ⟨encT, matchedT⟩
  · exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)


theorem gb10_fccmp_outcome {real : Type} [SailReal real]
    (x : Fccmp.Fields) (s : State) (ready : UserReady Fccmp.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fccmp.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fccmp.form.seeIndex s.regs}
  have phaseT : CycleExecReady t := cycleExecReady_see s Fccmp.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := matched
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have source := Fccmp.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_outcome (Fccmp.encode x) s phase (Fccmp.body real bti x) t source
  apply formatDecode_outcome x.ftype (Fccmp.valid real bti · x) (Fccmp.invalid bti) t
  · intro fmt
    apply gb10_eodProgram_outcome bti _ t phaseT encT matchedT
    intro _
    exact compareProgram_outcome (real := real) (Fccmp.selection x) fmt (Fccmp.srcN x) (Fccmp.srcM x) false
      t cfg (gb10_fpAccessOutcome t cfg phaseT encT matchedT) phaseT gb10_scalarFpOutcomeEdges ⟨encT, matchedT⟩
  · exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)


end IsaWitness.Chip.GB10
end
