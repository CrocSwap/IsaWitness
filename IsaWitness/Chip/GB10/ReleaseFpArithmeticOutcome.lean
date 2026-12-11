/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpProgramOutcome
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpArithmeticRaises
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

theorem gb10_scalarFpOutcomeEdges :
    FpOutcomeEdges (fun r => ThisInstrA64 r ∧ MatchesChipFull gb10 r) := by
  constructor
  · intro r v h
    exact ⟨thisInstrA64_iff.2 ((thisInstrA64_iff (r := r)).1 h.1), h.2⟩
  · intro except ctrl s config ready h
    exact gb10_fpProcessException_outcome except ctrl s config ready h.1 h.2

theorem gb10_fadd_outcome {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fadd.Fields) (s : State) (ready : UserReady Fadd.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fadd.encode x)) s := by
  apply gb10_decoderOutcome_atPrefix (sites := []) x s ready phase encoding matched
    (Fadd.decode_eq real x s.regs._PC.toNat s ready)
  intro _ _
  let t : State := {s with regs := Register.SEE.set Fadd.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have phaseT : CycleExecReady t := cycleExecReady_see s Fadd.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchT : MatchesChipFull gb10 t.regs := matched
  have access := gb10_fpAccessOutcome t cfg phaseT encT matchT
  apply decoderOutcome_of_eq (Fadd.program_run real x t cfg)
  unfold Fadd.program
  apply formatProgram_outcome x.ftype _ t phaseT
  intro fmt
  exact calculation_outcome fmt (Fadd.dst x) (Fadd.srcN x)
    (binaryOperands fmt (Fadd.srcN x) (Fadd.srcM x))
    (fun args ctrl => fpAdd (real := real) fmt args.1 args.2 ctrl true)
    t cfg access gb10_scalarFpOutcomeEdges ⟨encT, matchT⟩
    (fun args ctrl => fpAdd_safe fmt args.1 args.2 ctrl true)


theorem gb10_fsub_outcome {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fsub.Fields) (s : State) (ready : UserReady Fsub.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fsub.encode x)) s := by
  apply gb10_decoderOutcome_atPrefix (sites := []) x s ready phase encoding matched
    (Fsub.decode_eq real x s.regs._PC.toNat s ready)
  intro _ _
  let t : State := {s with regs := Register.SEE.set Fsub.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have phaseT : CycleExecReady t := cycleExecReady_see s Fsub.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchT : MatchesChipFull gb10 t.regs := matched
  have access := gb10_fpAccessOutcome t cfg phaseT encT matchT
  apply decoderOutcome_of_eq (Fsub.program_run real x t cfg)
  unfold Fsub.program
  apply formatProgram_outcome x.ftype _ t phaseT
  intro fmt
  exact calculation_outcome fmt (Fsub.dst x) (Fsub.srcN x)
    (binaryOperands fmt (Fsub.srcN x) (Fsub.srcM x))
    (fun args ctrl => fpSub (real := real) fmt args.1 args.2 ctrl true)
    t cfg access gb10_scalarFpOutcomeEdges ⟨encT, matchT⟩
    (fun args ctrl => fpSub_safe fmt args.1 args.2 ctrl true)


theorem gb10_fmul_outcome {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fmul.Fields) (s : State) (ready : UserReady Fmul.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fmul.encode x)) s := by
  apply gb10_decoderOutcome_atPrefix (sites := []) x s ready phase encoding matched
    (Fmul.decode_eq real x s.regs._PC.toNat s ready)
  intro _ _
  let t : State := {s with regs := Register.SEE.set Fmul.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have phaseT : CycleExecReady t := cycleExecReady_see s Fmul.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchT : MatchesChipFull gb10 t.regs := matched
  have access := gb10_fpAccessOutcome t cfg phaseT encT matchT
  apply decoderOutcome_of_eq (Fmul.program_run real x t cfg)
  unfold Fmul.program
  apply formatProgram_outcome x.ftype _ t phaseT
  intro fmt
  exact calculation_outcome fmt (Fmul.dst x) (Fmul.srcN x)
    (binaryOperands fmt (Fmul.srcN x) (Fmul.srcM x))
    (fun args ctrl => fpMul (real := real) fmt args.1 args.2 ctrl)
    t cfg access gb10_scalarFpOutcomeEdges ⟨encT, matchT⟩
    (fun args ctrl => fpMul_safe fmt args.1 args.2 ctrl)


theorem gb10_fdiv_outcome {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fdiv.Fields) (s : State) (ready : UserReady Fdiv.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fdiv.encode x)) s := by
  apply gb10_decoderOutcome_atPrefix (sites := []) x s ready phase encoding matched
    (Fdiv.decode_eq real x s.regs._PC.toNat s ready)
  intro _ _
  let t : State := {s with regs := Register.SEE.set Fdiv.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have phaseT : CycleExecReady t := cycleExecReady_see s Fdiv.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchT : MatchesChipFull gb10 t.regs := matched
  have access := gb10_fpAccessOutcome t cfg phaseT encT matchT
  apply decoderOutcome_of_eq (Fdiv.program_run real x t cfg)
  unfold Fdiv.program
  apply formatProgram_outcome x.ftype _ t phaseT
  intro fmt
  exact calculation_outcome fmt (Fdiv.dst x) (Fdiv.srcN x)
    (binaryOperands fmt (Fdiv.srcN x) (Fdiv.srcM x))
    (fun args ctrl => fpDiv (real := real) fmt args.1 args.2 ctrl)
    t cfg access gb10_scalarFpOutcomeEdges ⟨encT, matchT⟩
    (fun args ctrl => fpDiv_safe fmt args.1 args.2 ctrl)


theorem gb10_fmadd_outcome {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fmadd.Fields) (s : State) (ready : UserReady Fmadd.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fmadd.encode x)) s := by
  apply gb10_decoderOutcome_atPrefix (sites := []) x s ready phase encoding matched
    (Fmadd.decode_eq real x s.regs._PC.toNat s ready)
  intro _ _
  let t : State := {s with regs := Register.SEE.set Fmadd.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have phaseT : CycleExecReady t := cycleExecReady_see s Fmadd.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchT : MatchesChipFull gb10 t.regs := matched
  have access := gb10_fpAccessOutcome t cfg phaseT encT matchT
  apply decoderOutcome_of_eq (Fmadd.program_run real x t cfg)
  unfold Fmadd.program
  apply formatProgram_outcome x.ftype _ t phaseT
  intro fmt
  exact calculation_outcome fmt (Fmadd.dst x) (Fmadd.srcA x)
    (fusedOperands fmt (Fmadd.srcA x) (Fmadd.srcN x) (Fmadd.srcM x))
    (fun args ctrl => fpMulAdd (real := real) fmt args.1 args.2.1 args.2.2 ctrl true)
    t cfg access gb10_scalarFpOutcomeEdges ⟨encT, matchT⟩
    (fun args ctrl => fpMulAdd_safe fmt args.1 args.2.1 args.2.2 ctrl true)


end IsaWitness.Chip.GB10
end
