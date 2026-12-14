/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.Inventory
public import IsaWitness.Forms.Proof.SveV1.P.Cases
public import IsaWitness.Forms.Proof.SveV1.P.WhileloEffects
public import IsaWitness.Forms.Proof.SveV1.P.WhileloEncode
public import IsaWitness.Forms.Proof.SveV1.P.WhileloReads

public section
namespace IsaWitness.Forms.Impl.Forms.Sve.Whilelo
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.Std.SveV1.Whilelo
set_option autoImplicit false

theorem facts (step : Step program) : ProgramFacts program where
  mask := encode_mask
  inj := encode_inj
  onto := encode_onto
  sat := sat .whilelo body []
  covers := covers .whilelo body []
  reads := reads
  writes := writes
  calls := calls
  choices := choices
  raises := by intro h; contradiction
  kinds := kinds
  invisible := by intro i h; cases h
  draws := draws
  step := step

end IsaWitness.Forms.Impl.Forms.Sve.Whilelo
