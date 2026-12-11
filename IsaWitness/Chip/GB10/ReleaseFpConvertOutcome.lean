/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpMoveProgramOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpConvertProgramOutcome
public import IsaWitness.Chip.GB10.ReleaseFpArithmeticOutcome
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

theorem gb10_fcvt_outcome {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fcvt.Fields) (s : State) (ready : UserReady Fcvt.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fcvt.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fcvt.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Fcvt.encode x) : SailM Unit) s =
      (Fcvt.tail real bti x).run t := by
    rw [(Fcvt.binding x).dispatch real _ s (BtiStep.ready_see Fcvt.form s ready)]
    have body := Fcvt.decode_run real bti x t rfl cfg
    rw [Fcvt.body, Case.ofLawful_prog] at body
    exact body
  apply decodeProgram_outcome (Fcvt.encode x) s phase _ t dispatch
  have phaseT := cycleExecReady_see s Fcvt.form.seeIndex phase
  have encT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := matched
  have access := gb10_fpAccessOutcome t cfg phaseT encT matchedT
  cases formats : Fcvt.formats x with
  | none =>
    simp only [Fcvt.tail, formats]
    exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)
  | some pair =>
    rcases pair with ⟨src, dst⟩
    simp only [Fcvt.tail, formats]
    apply gb10_eodProgram_outcome bti _ t phaseT encT matchedT
    intro _
    exact calculation_outcome dst (Fcvt.dst x) (Fcvt.dst x) (SimdReg.readV (Fcvt.src x) src.bits)
      (Precision.convert (real := real) src dst) t cfg access gb10_scalarFpOutcomeEdges ⟨encT, matchedT⟩ (precisionConvert_safe src dst)


theorem gb10_scvtf_outcome {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Scvtf.Fields) (s : State) (ready : UserReady Scvtf.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Scvtf.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set Scvtf.form.seeIndex s.regs}
  let t := BtiStep.bumpsState Scvtf.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Scvtf.encode x) : SailM Unit) s =
      (Scvtf.tail real bti x).run t := by
    rw [(Scvtf.binding x).dispatch real _ s (BtiStep.ready_see Scvtf.form s ready)]
    have runBody := Scvtf.decode_run real bti x decoded rfl (ReadyBtiStep.preparedConfig ready _ [])
    rw [Scvtf.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply decodeProgram_outcome (Scvtf.encode x) s phase _ t dispatch
  have regT : t.regs = decoded.regs := BtiStep.bumpsState_regs _ _
  have phaseT : CycleExecReady t := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs regT
    (cycleExecReady_see s Scvtf.form.seeIndex phase)
  have encT : ThisInstrA64 t.regs := regT ▸ thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := regT ▸ matched
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ Scvtf.sites
  have access := gb10_fpAccessOutcome t cfg phaseT encT matchedT
  apply formatDecode_outcome x.ftype (Scvtf.valid real bti · x) (ConvertForms.invalid bti) t
  · intro fmt
    exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ =>
      convertProgram_outcome (real := real) fmt (Scvtf.size x) (Scvtf.dst x) x.rn false t
        (ReadyBtiStep.preparedConfig ready _ Scvtf.sites) access gb10_scalarFpOutcomeEdges ⟨encT, matchedT⟩)
  · exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)


theorem gb10_ucvtf_outcome {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Ucvtf.Fields) (s : State) (ready : UserReady Ucvtf.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Ucvtf.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set Ucvtf.form.seeIndex s.regs}
  let t := BtiStep.bumpsState Ucvtf.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Ucvtf.encode x) : SailM Unit) s =
      (Ucvtf.tail real bti x).run t := by
    rw [(Ucvtf.binding x).dispatch real _ s (BtiStep.ready_see Ucvtf.form s ready)]
    have runBody := Ucvtf.decode_run real bti x decoded rfl (ReadyBtiStep.preparedConfig ready _ [])
    rw [Ucvtf.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply decodeProgram_outcome (Ucvtf.encode x) s phase _ t dispatch
  have regT : t.regs = decoded.regs := BtiStep.bumpsState_regs _ _
  have phaseT : CycleExecReady t := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs regT
    (cycleExecReady_see s Ucvtf.form.seeIndex phase)
  have encT : ThisInstrA64 t.regs := regT ▸ thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := regT ▸ matched
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ Ucvtf.sites
  have access := gb10_fpAccessOutcome t cfg phaseT encT matchedT
  apply formatDecode_outcome x.ftype (Ucvtf.valid real bti · x) (ConvertForms.invalid bti) t
  · intro fmt
    exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ =>
      convertProgram_outcome (real := real) fmt (Ucvtf.size x) (Ucvtf.dst x) x.rn true t
        (ReadyBtiStep.preparedConfig ready _ Ucvtf.sites) access gb10_scalarFpOutcomeEdges ⟨encT, matchedT⟩)
  · exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)


theorem gb10_fcvtzs_outcome {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fcvtzs.Fields) (s : State) (ready : UserReady Fcvtzs.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fcvtzs.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set Fcvtzs.form.seeIndex s.regs}
  let t := BtiStep.bumpsState Fcvtzs.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Fcvtzs.encode x) : SailM Unit) s =
      (Fcvtzs.tail real bti x).run t := by
    rw [(Fcvtzs.binding x).dispatch real _ s (BtiStep.ready_see Fcvtzs.form s ready)]
    have runBody := Fcvtzs.decode_run real bti x decoded rfl (ReadyBtiStep.preparedConfig ready _ [])
    rw [Fcvtzs.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply decodeProgram_outcome (Fcvtzs.encode x) s phase _ t dispatch
  have regT : t.regs = decoded.regs := BtiStep.bumpsState_regs _ _
  have phaseT : CycleExecReady t := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs regT
    (cycleExecReady_see s Fcvtzs.form.seeIndex phase)
  have encT : ThisInstrA64 t.regs := regT ▸ thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := regT ▸ matched
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ Fcvtzs.sites
  have access := gb10_fpAccessOutcome t cfg phaseT encT matchedT
  apply formatDecode_outcome x.ftype (Fcvtzs.valid real bti · x) (ToIntForms.invalid bti) t
  · intro fmt
    exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ =>
      toIntProgram_outcome (real := real) fmt (Fcvtzs.size x) x.rd (Fcvtzs.src x) false t
        (ReadyBtiStep.preparedConfig ready _ Fcvtzs.sites) access gb10_scalarFpOutcomeEdges ⟨encT, matchedT⟩)
  · exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)


theorem gb10_fcvtzu_outcome {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Fcvtzu.Fields) (s : State) (ready : UserReady Fcvtzu.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Fcvtzu.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set Fcvtzu.form.seeIndex s.regs}
  let t := BtiStep.bumpsState Fcvtzu.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Fcvtzu.encode x) : SailM Unit) s =
      (Fcvtzu.tail real bti x).run t := by
    rw [(Fcvtzu.binding x).dispatch real _ s (BtiStep.ready_see Fcvtzu.form s ready)]
    have runBody := Fcvtzu.decode_run real bti x decoded rfl (ReadyBtiStep.preparedConfig ready _ [])
    rw [Fcvtzu.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply decodeProgram_outcome (Fcvtzu.encode x) s phase _ t dispatch
  have regT : t.regs = decoded.regs := BtiStep.bumpsState_regs _ _
  have phaseT : CycleExecReady t := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs regT
    (cycleExecReady_see s Fcvtzu.form.seeIndex phase)
  have encT : ThisInstrA64 t.regs := regT ▸ thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchedT : MatchesChipFull gb10 t.regs := regT ▸ matched
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ Fcvtzu.sites
  have access := gb10_fpAccessOutcome t cfg phaseT encT matchedT
  apply formatDecode_outcome x.ftype (Fcvtzu.valid real bti · x) (ToIntForms.invalid bti) t
  · intro fmt
    exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ =>
      toIntProgram_outcome (real := real) fmt (Fcvtzu.size x) x.rd (Fcvtzu.src x) true t
        (ReadyBtiStep.preparedConfig ready _ Fcvtzu.sites) access gb10_scalarFpOutcomeEdges ⟨encT, matchedT⟩)
  · exact gb10_eodProgram_outcome bti _ t phaseT encT matchedT (fun _ => cycleDecodeOutcome_of_undefined rfl phaseT)


end IsaWitness.Chip.GB10
end
