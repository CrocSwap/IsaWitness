/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBrProgram
public import IsaWitness.Std.Cycle.RegistryV2.Region
public import IsaWitness.Std.Cycle.RegistryV2.Step
public import IsaWitness.Std.Cycle.RegistryV2.Effects
import IsaWitness.Std.Cycle.RegistryV2.Sve.CaseReady
import IsaWitness.Std.Forms.Sve.St1bBr.Binding
import IsaWitness.Std.Forms.Sve.St1bBr.Effects
import IsaWitness.Std.Forms.Sve.St1bBr.Decode
import IsaWitness.Std.Forms.Sve.St1bBr.Reads
import IsaWitness.Std.Cycle.Proof.S3SveFrameBytes
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.RegistryV2.Sve
open Sail ArmFull IsaWitness.Std.Forms.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem st1bBrRegion : Region st1bBrProgram where
  mask := St1bBr.encode_mask
  injective := St1bBr.encode_inj
  onto := fun w hw _ => St1bBr.encode_onto w hw
  sat := caseSat (d := st1bBr) (by decide) rfl St1bBr.body
  covers := caseCovers (d := st1bBr) St1bBr.body
  lawfulFP := by intro h; cases h

theorem st1bBrStep : Step st1bBrProgram := by
  refine caseStep (d := st1bBr) St1bBr.body St1bBr.encode ?_
  intro b real _ x pc s ready hb
  rw [(St1bBr.binding x).dispatch real pc s (decide_eq_true ready.seeLt)]
  exact St1bBr.decode_eq x { s with regs := Register.SEE.set st1bBr.seeIndex s.regs } b
    ⟨ready.el0, ready.aarch64, ready.noAArch32Above, ready.aa64el0, ready.securityEncoding,
      ready.implementationParameters⟩ hb

theorem st1bBrEffects : Effects st1bBrProgram where
  reads := EodCases.reads_ok St1bBr.body st1bBr.seeIndex [] Bytes.reads St1bBr.body_reads
  «writes» := fun c hc real _ x => (St1bBr.st1bBrCaseEffects st1bBr.seeIndex c hc real x).1
  «calls» := fun c hc real _ x => (St1bBr.st1bBrCaseEffects _ c hc real x).2.1
  choices := fun c hc real _ x => (St1bBr.st1bBrCaseEffects _ c hc real x).2.2
  raises := by intro h; cases h
  kinds := fun c hc real _ x => (Cycle.Proof.Sve.st1bBr_frame st1bBr.seeIndex c hc real x).1.2.2
  invisible := by intro i hi; cases hi

end IsaWitness.Std.RegistryV2.Sve
end
