/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.DupProgram
public import IsaWitness.Std.Cycle.RegistryV2.Region
public import IsaWitness.Std.Cycle.RegistryV2.Step
public import IsaWitness.Std.Cycle.RegistryV2.Effects
import IsaWitness.Std.Cycle.RegistryV2.Sve.CaseReady
import IsaWitness.Std.Forms.Sve.Dup.Binding
import IsaWitness.Std.Forms.Sve.Dup.Effects
import IsaWitness.Std.Forms.Sve.Dup.Decode
import IsaWitness.Std.Forms.Sve.Dup.Reads
import IsaWitness.Std.Cycle.Proof.S3SveFrameDup
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.RegistryV2.Sve
open Sail ArmFull IsaWitness.Std.Forms.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem dupRegion : Region dupProgram where
  mask := Dup.encode_mask
  injective := Dup.encode_inj
  onto := fun w hw _ => Dup.encode_onto w hw
  sat := caseSat (d := dup) (by decide) rfl Dup.body
  covers := caseCovers (d := dup) Dup.body
  lawfulFP := by intro h; cases h

theorem dupStep : Step dupProgram := by
  refine caseStep (d := dup) Dup.body Dup.encode ?_
  intro b real _ x pc s ready hb
  rw [(Dup.binding x).dispatch real pc s (decide_eq_true ready.seeLt)]
  exact Dup.decode_eq x { s with regs := Register.SEE.set dup.seeIndex s.regs } b
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩ hb

theorem dupEffects : Effects dupProgram where
  reads := EodCases.reads_ok Dup.body dup.seeIndex [] Dup.reads Dup.body_reads
  «writes» := fun c hc real _ x => (Dup.dupCaseEffects dup.seeIndex c hc real x).1
  «calls» := fun c hc real _ x => (Dup.dupCaseEffects _ c hc real x).2.1
  choices := fun c hc real _ x => (Dup.dupCaseEffects _ c hc real x).2.2
  raises := by intro h; cases h
  kinds := fun c hc real _ x => (Cycle.Proof.Sve.dup_frame dup.seeIndex c hc real x).2.2
  invisible := by intro i hi; cases hi

end IsaWitness.Std.RegistryV2.Sve
end
