/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiProgram
public import IsaWitness.Std.Cycle.RegistryV2.Region
public import IsaWitness.Std.Cycle.RegistryV2.Step
public import IsaWitness.Std.Cycle.RegistryV2.Effects
import IsaWitness.Std.Cycle.RegistryV2.Sve.CaseReady
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Effects
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
import IsaWitness.Std.Forms.Sve.Ld1bBi.Reads
import IsaWitness.Std.Cycle.Proof.S3SveFrameBytes
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.RegistryV2.Sve
open Sail ArmFull IsaWitness.Std.Forms.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem ld1bBiRegion : Region ld1bBiProgram where
  mask := Ld1bBi.encode_mask
  injective := Ld1bBi.encode_inj
  onto := fun w hw _ => Ld1bBi.encode_onto w hw
  sat := caseSat (d := ld1bBi) (by decide) rfl Ld1bBi.body
  covers := caseCovers (d := ld1bBi) Ld1bBi.body
  lawfulFP := by intro h; cases h

theorem ld1bBiStep : Step ld1bBiProgram := by
  refine caseStep (d := ld1bBi) Ld1bBi.body Ld1bBi.encode ?_
  intro b real _ x pc s ready hb
  rw [(Ld1bBi.binding x).dispatch real pc s (decide_eq_true ready.seeLt)]
  exact Ld1bBi.decode_eq x { s with regs := Register.SEE.set ld1bBi.seeIndex s.regs } b
    ⟨ready.el0, ready.aarch64, ready.noAArch32Above, ready.aa64el0, ready.securityEncoding,
      ready.implementationParameters⟩ hb

theorem ld1bBiEffects : Effects ld1bBiProgram where
  reads := EodCases.reads_ok Ld1bBi.body ld1bBi.seeIndex [] Bytes.reads Ld1bBi.body_reads
  «writes» := fun c hc real _ x => (Ld1bBi.ld1bBiCaseEffects ld1bBi.seeIndex c hc real x).1
  «calls» := fun c hc real _ x => (Ld1bBi.ld1bBiCaseEffects _ c hc real x).2.1
  choices := fun c hc real _ x => (Ld1bBi.ld1bBiCaseEffects _ c hc real x).2.2
  raises := by intro h; cases h
  kinds := fun c hc real _ x => (Cycle.Proof.Sve.ld1bBi_frame ld1bBi.seeIndex c hc real x).1.2.2
  invisible := by intro i hi; cases hi

end IsaWitness.Std.RegistryV2.Sve
end
