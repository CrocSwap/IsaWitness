/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBiProgram
public import IsaWitness.Std.Cycle.RegistryV2.Region
public import IsaWitness.Std.Cycle.RegistryV2.Step
public import IsaWitness.Std.Cycle.RegistryV2.Effects
import IsaWitness.Std.Cycle.RegistryV2.Sve.CaseReady
import IsaWitness.Std.Forms.Sve.St1bBi.Binding
import IsaWitness.Std.Forms.Sve.St1bBi.Effects
import IsaWitness.Std.Forms.Sve.St1bBi.Decode
import IsaWitness.Std.Forms.Sve.St1bBi.Reads
import IsaWitness.Std.Cycle.Proof.S3SveFrameBytes
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.RegistryV2.Sve
open Sail ArmFull IsaWitness.Std.Forms.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem st1bBiRegion : Region st1bBiProgram where
  mask := St1bBi.encode_mask
  injective := St1bBi.encode_inj
  onto := fun w hw _ => St1bBi.encode_onto w hw
  sat := caseSat (d := st1bBi) (by decide) rfl St1bBi.body
  covers := caseCovers (d := st1bBi) St1bBi.body
  lawfulFP := by intro h; cases h

theorem st1bBiStep : Step st1bBiProgram := by
  refine caseStep (d := st1bBi) St1bBi.body St1bBi.encode ?_
  intro b real _ x pc s ready hb
  rw [(St1bBi.binding x).dispatch real pc s (decide_eq_true ready.seeLt)]
  exact St1bBi.decode_eq x { s with regs := Register.SEE.set st1bBi.seeIndex s.regs } b
    ⟨ready.el0, ready.aarch64, ready.noAArch32Above, ready.aa64el0, ready.securityEncoding,
      ready.implementationParameters⟩ hb

theorem st1bBiEffects : Effects st1bBiProgram where
  reads := EodCases.reads_ok St1bBi.body st1bBi.seeIndex [] Bytes.reads St1bBi.body_reads
  «writes» := fun c hc real _ x => (St1bBi.st1bBiCaseEffects st1bBi.seeIndex c hc real x).1
  «calls» := fun c hc real _ x => (St1bBi.st1bBiCaseEffects _ c hc real x).2.1
  choices := fun c hc real _ x => (St1bBi.st1bBiCaseEffects _ c hc real x).2.2
  raises := by intro h; cases h
  kinds := fun c hc real _ x => (Cycle.Proof.Sve.st1bBi_frame st1bBi.seeIndex c hc real x).1.2.2
  invisible := by intro i hi; cases hi

end IsaWitness.Std.RegistryV2.Sve
end
