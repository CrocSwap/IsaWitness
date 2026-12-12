/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.WhileloProgram
public import IsaWitness.Std.Cycle.RegistryV2.Region
public import IsaWitness.Std.Cycle.RegistryV2.Step
public import IsaWitness.Std.Cycle.RegistryV2.Effects
import IsaWitness.Std.Cycle.RegistryV2.Sve.CaseReady
import IsaWitness.Std.Forms.Sve.Whilelo.Binding
import IsaWitness.Std.Forms.Sve.Whilelo.Effects
import IsaWitness.Std.Forms.Sve.Whilelo.Decode
import IsaWitness.Std.Forms.Sve.Whilelo.Reads
import IsaWitness.Std.Cycle.Proof.S3SveFramePred
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.RegistryV2.Sve
open Sail ArmFull IsaWitness.Std.Forms.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem whileloRegion : Region whileloProgram where
  mask := Whilelo.encode_mask
  injective := Whilelo.encode_inj
  onto := fun w hw _ => Whilelo.encode_onto w hw
  sat := caseSat (d := whilelo) (by decide) rfl Whilelo.body
  covers := caseCovers (d := whilelo) Whilelo.body
  lawfulFP := by intro h; cases h

theorem whileloStep : Step whileloProgram := by
  refine caseStep (d := whilelo) Whilelo.body Whilelo.encode ?_
  intro b real _ x pc s ready hb
  rw [(Whilelo.binding x).dispatch real pc s (decide_eq_true ready.seeLt)]
  exact Whilelo.decode_eq x { s with regs := Register.SEE.set whilelo.seeIndex s.regs } b
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩ hb

theorem whileloEffects : Effects whileloProgram where
  reads := EodCases.reads_ok Whilelo.body whilelo.seeIndex [] Whilelo.reads Whilelo.body_reads
  «writes» := fun c hc real _ x => (Whilelo.whileloCaseEffects whilelo.seeIndex c hc real x).1
  «calls» := fun c hc real _ x => (Whilelo.whileloCaseEffects _ c hc real x).2.1
  choices := fun c hc real _ x => (Whilelo.whileloCaseEffects _ c hc real x).2.2
  raises := by intro h; cases h
  kinds := fun c hc real _ x => (Cycle.Proof.Sve.whilelo_frame whilelo.seeIndex c hc real x).2.2
  invisible := by intro i hi; cases hi

end IsaWitness.Std.RegistryV2.Sve
end
