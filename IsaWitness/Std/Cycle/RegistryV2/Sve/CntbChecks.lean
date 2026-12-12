/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.CntbProgram
public import IsaWitness.Std.Cycle.RegistryV2.Region
public import IsaWitness.Std.Cycle.RegistryV2.Step
public import IsaWitness.Std.Cycle.RegistryV2.Effects
import IsaWitness.Std.Cycle.RegistryV2.Sve.CaseReady
import IsaWitness.Std.Forms.Sve.Cntb.Binding
import IsaWitness.Std.Forms.Sve.Cntb.Effects
import IsaWitness.Std.Forms.Sve.Cntb.Decode
import IsaWitness.Std.Cycle.Proof.S3SveFrameCntb
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.RegistryV2.Sve
open Sail ArmFull IsaWitness.Std.Forms.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem cntbRegion : Region cntbProgram where
  mask := Cntb.encode_mask
  injective := Cntb.encode_inj
  onto := fun w hw _ => Cntb.encode_onto w hw
  sat := caseSat (d := cntb) (by decide) rfl Cntb.body
  covers := caseCovers (d := cntb) Cntb.body
  lawfulFP := by intro h; cases h

theorem cntbStep : Step cntbProgram := by
  refine caseStep (d := cntb) Cntb.body Cntb.encode ?_
  intro b real _ x pc s ready hb
  rw [(Cntb.binding x).dispatch real pc s (decide_eq_true ready.seeLt)]
  exact Cntb.decode_eq x { s with regs := Register.SEE.set cntb.seeIndex s.regs } b
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩ hb

theorem cntbEffects : Effects cntbProgram where
  reads := EodCases.reads_ok Cntb.body cntb.seeIndex [] Cntb.reads Cntb.body_reads
  «writes» := fun c hc real _ x => (Cntb.cntbCaseEffects cntb.seeIndex c hc real x).1
  «calls» := fun c hc real _ x => (Cntb.cntbCaseEffects _ c hc real x).2.1
  choices := fun c hc real _ x => (Cntb.cntbCaseEffects _ c hc real x).2.2
  raises := by intro h; cases h
  kinds := fun c hc real _ x => (Cycle.Proof.Sve.cntb_frame cntb.seeIndex c hc real x).2.2
  invisible := by intro i hi; cases hi

end IsaWitness.Std.RegistryV2.Sve
end
