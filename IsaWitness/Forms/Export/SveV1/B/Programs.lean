/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.Cases
public import IsaWitness.Forms.Proof.SveV1.B.CaseReads
public import IsaWitness.Forms.Proof.SveV1.B.Effects
public import IsaWitness.Forms.Proof.SveV1.B.St1bBiEncode
public import IsaWitness.Forms.Proof.SveV1.B.St1bBrEncode
public import IsaWitness.Forms.Proof.SveV1.B.Ld1bBiEncode
public import IsaWitness.Forms.Proof.SveV1.B.Ld1bBrEncode
public import IsaWitness.Forms.Interface.SveV1.B

public section
namespace IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.Std IsaWitness.Std.SveV1
set_option autoImplicit false
set_option maxRecDepth 12000

namespace St1bBi
open IsaWitness.Std.SveV1.St1bBi

theorem facts (step : Step program) : ProgramFacts program where
  mask := encode_mask
  inj := encode_inj
  onto := encode_onto
  sat := sat .st1bBi body []
  covers := covers .st1bBi body []
  reads := allReads
  writes := fun c hc r inst x => (allEffects c hc r x).writes
  calls := fun c hc r inst x => (allEffects c hc r x).callsOk
  choices := fun c hc r inst x => (allEffects c hc r x).choices
  kinds := fun c hc r inst x => (allEffects c hc r x).kinds
  draws := fun c hc r inst x => (allEffects c hc r x).draws
  raises := by intro h; contradiction
  invisible := by intro i h; cases h
  step := step

end St1bBi

namespace St1bBr
open IsaWitness.Std.SveV1.St1bBr

theorem facts (step : Step program) : ProgramFacts program where
  mask := encode_mask
  inj := encode_inj
  onto := encode_onto
  sat := sat .st1bBr body []
  covers := covers .st1bBr body []
  reads := allReads
  writes := fun c hc r inst x => (allEffects c hc r x).writes
  calls := fun c hc r inst x => (allEffects c hc r x).callsOk
  choices := fun c hc r inst x => (allEffects c hc r x).choices
  kinds := fun c hc r inst x => (allEffects c hc r x).kinds
  draws := fun c hc r inst x => (allEffects c hc r x).draws
  raises := by intro h; contradiction
  invisible := by intro i h; cases h
  step := step

end St1bBr

namespace Ld1bBi
open IsaWitness.Std.SveV1.Ld1bBi

theorem facts (step : Step program) : ProgramFacts program where
  mask := encode_mask
  inj := encode_inj
  onto := encode_onto
  sat := sat .ld1bBi body []
  covers := covers .ld1bBi body []
  reads := allReads
  writes := fun c hc r inst x => (allEffects c hc r x).writes
  calls := fun c hc r inst x => (allEffects c hc r x).callsOk
  choices := fun c hc r inst x => (allEffects c hc r x).choices
  kinds := fun c hc r inst x => (allEffects c hc r x).kinds
  draws := fun c hc r inst x => (allEffects c hc r x).draws
  raises := by intro h; contradiction
  invisible := by intro i h; cases h
  step := step

end Ld1bBi

namespace Ld1bBr
open IsaWitness.Std.SveV1.Ld1bBr

theorem facts (step : Step program) : ProgramFacts program where
  mask := encode_mask
  inj := encode_inj
  onto := encode_onto
  sat := sat .ld1bBr body []
  covers := covers .ld1bBr body []
  reads := allReads
  writes := fun c hc r inst x => (allEffects c hc r x).writes
  calls := fun c hc r inst x => (allEffects c hc r x).callsOk
  choices := fun c hc r inst x => (allEffects c hc r x).choices
  kinds := fun c hc r inst x => (allEffects c hc r x).kinds
  draws := fun c hc r inst x => (allEffects c hc r x).draws
  raises := by intro h; contradiction
  invisible := by intro i h; cases h
  step := step

end Ld1bBr

theorem byteFacts (ldBr : Step Ld1bBr.program) (ldBi : Step Ld1bBi.program)
    (stBr : Step St1bBr.program) (stBi : Step St1bBi.program) :
    ByteFacts (inventory bytePrograms) :=
  ⟨Ld1bBr.facts ldBr, Ld1bBi.facts ldBi, St1bBr.facts stBr, St1bBi.facts stBi⟩

end IsaWitness.Forms.Impl.Forms.Sve
