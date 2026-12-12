/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBrProgram
public import IsaWitness.Std.Cycle.RegistryV2.Region
public import IsaWitness.Std.Cycle.RegistryV2.Step
public import IsaWitness.Std.Cycle.RegistryV2.Effects
import IsaWitness.Std.Cycle.RegistryV2.Sve.CaseReady
import IsaWitness.Std.Forms.Sve.Ld1bBr.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBr.Effects
import IsaWitness.Std.Forms.Sve.Ld1bBr.Decode
import IsaWitness.Std.Forms.Sve.Ld1bBr.Reads
import IsaWitness.Std.Cycle.Proof.S3SveFrameBytes
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.RegistryV2.Sve
open Sail ArmFull IsaWitness.Std.Forms.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem ld1bBrRegion : Region ld1bBrProgram where
  mask := Ld1bBr.encode_mask
  injective := Ld1bBr.encode_inj
  onto := fun w hw _ => Ld1bBr.encode_onto w hw
  sat := caseSat (d := ld1bBr) (by decide) rfl Ld1bBr.body
  covers := caseCovers (d := ld1bBr) Ld1bBr.body
  lawfulFP := by intro h; cases h

theorem ld1bBrStep : Step ld1bBrProgram := by
  refine caseStep (d := ld1bBr) Ld1bBr.body Ld1bBr.encode ?_
  intro b real _ x pc s ready hb
  rw [(Ld1bBr.binding x).dispatch real pc s (decide_eq_true ready.seeLt)]
  exact Ld1bBr.decode_eq x { s with regs := Register.SEE.set ld1bBr.seeIndex s.regs } b
    ⟨ready.el0, ready.aarch64, ready.noAArch32Above, ready.aa64el0, ready.securityEncoding,
      ready.implementationParameters⟩ hb

theorem ld1bBrEffects : Effects ld1bBrProgram where
  reads := EodCases.reads_ok Ld1bBr.body ld1bBr.seeIndex [] Bytes.reads Ld1bBr.body_reads
  «writes» := fun c hc real _ x => (Ld1bBr.ld1bBrCaseEffects ld1bBr.seeIndex c hc real x).1
  «calls» := fun c hc real _ x => (Ld1bBr.ld1bBrCaseEffects _ c hc real x).2.1
  choices := fun c hc real _ x => (Ld1bBr.ld1bBrCaseEffects _ c hc real x).2.2
  raises := by intro h; cases h
  kinds := fun c hc real _ x => (Cycle.Proof.Sve.ld1bBr_frame ld1bBr.seeIndex c hc real x).1.2.2
  invisible := by intro i hi; cases hi

end IsaWitness.Std.RegistryV2.Sve
end
