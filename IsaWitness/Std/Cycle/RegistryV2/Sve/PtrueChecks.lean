/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PtrueProgram
public import IsaWitness.Std.Cycle.RegistryV2.Region
public import IsaWitness.Std.Cycle.RegistryV2.Step
public import IsaWitness.Std.Cycle.RegistryV2.Effects
import IsaWitness.Std.Cycle.RegistryV2.Sve.CaseReady
import IsaWitness.Std.Forms.Sve.Ptrue.Binding
import IsaWitness.Std.Forms.Sve.Ptrue.Effects
import IsaWitness.Std.Forms.Sve.Ptrue.Decode
import IsaWitness.Std.Forms.Sve.Ptrue.Reads
import IsaWitness.Std.Cycle.Proof.S3SveFramePred
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.RegistryV2.Sve
open Sail ArmFull IsaWitness.Std.Forms.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem ptrueRegion : Region ptrueProgram where
  mask := Ptrue.encode_mask
  injective := Ptrue.encode_inj
  onto := fun w hw _ => Ptrue.encode_onto w hw
  sat := caseSat (d := ptrue) (by decide) rfl Ptrue.body
  covers := caseCovers (d := ptrue) Ptrue.body
  lawfulFP := by intro h; cases h

theorem ptrueStep : Step ptrueProgram := by
  refine caseStep (d := ptrue) Ptrue.body Ptrue.encode ?_
  intro b real _ x pc s ready hb
  rw [(Ptrue.binding x).dispatch real pc s (decide_eq_true ready.seeLt)]
  exact Ptrue.decode_eq x { s with regs := Register.SEE.set ptrue.seeIndex s.regs } b
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩ hb

theorem ptrueEffects : Effects ptrueProgram where
  reads := EodCases.reads_ok Ptrue.body ptrue.seeIndex [] Ptrue.reads Ptrue.body_reads
  «writes» := fun c hc real _ x => (Ptrue.ptrueCaseEffects ptrue.seeIndex c hc real x).1
  «calls» := fun c hc real _ x => (Ptrue.ptrueCaseEffects _ c hc real x).2.1
  choices := fun c hc real _ x => (Ptrue.ptrueCaseEffects _ c hc real x).2.2
  raises := by intro h; cases h
  kinds := fun c hc real _ x => (Cycle.Proof.Sve.ptrue_frame ptrue.seeIndex c hc real x).2.2
  invisible := by intro i hi; cases hi

end IsaWitness.Std.RegistryV2.Sve
end
