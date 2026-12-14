/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.Cases
public import IsaWitness.Forms.Proof.SveV1.P.CntbEffects
public import IsaWitness.Forms.Proof.SveV1.P.CntbEncode
import IsaWitness.Forms.Table.SveV1.AccessGate

public section
namespace IsaWitness.Forms.Impl.Forms.Sve.Cntb
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.Forms.Table.SveV1.AccessGate
set_option autoImplicit false

theorem reads : program.Every (·.Reads program.reads) := by
  intro c hc real inst x
  have both (b : Bool) : (BtiStep.decodePrefix 1346 [] (body b x)).Reads program.reads :=
    BtiStep.prefix_reads _ _ _ (sveBody_reads b (finish x.imm4 x.pattern x.rd) (fun _ h => h)
      (sveCount_reads x.rd (countValue x.imm4 x.pattern)
        (fun _ _ heq => by unfold countValue; rw [heq])))
  rcases List.mem_cons.mp hc with rfl | h
  · exact both false
  · rw [List.mem_singleton.mp h]
    exact both true

theorem facts (step : Step program) : ProgramFacts program where
  mask := encode_mask
  inj := encode_inj
  onto := encode_onto
  sat := sat .cntb body []
  covers := covers .cntb body []
  reads := reads
  writes := writes
  calls := calls
  choices := choices
  raises := by intro h; contradiction
  kinds := kinds
  invisible := by intro i h; cases h
  draws := draws
  step := step

end IsaWitness.Forms.Impl.Forms.Sve.Cntb
