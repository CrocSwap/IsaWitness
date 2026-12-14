/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.Cases
public import IsaWitness.Forms.Proof.SveV1.P.PtrueEffects
public import IsaWitness.Forms.Proof.SveV1.P.PtrueEncode
public import IsaWitness.Forms.Proof.SveV1.P.PtrueReads

public section
namespace IsaWitness.Forms.Impl.Forms.Sve.Ptrue
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.Std.SveV1.Ptrue
set_option autoImplicit false

theorem facts (step : Step program) : ProgramFacts program where
  mask := encode_mask
  inj := encode_inj
  onto := encode_onto
  sat := sat .ptrue body []
  covers := covers .ptrue body []
  reads := reads
  writes := writes
  calls := calls
  choices := choices
  raises := by intro h; contradiction
  kinds := kinds
  invisible := by intro i h; cases h
  draws := draws
  step := step

end IsaWitness.Forms.Impl.Forms.Sve.Ptrue
