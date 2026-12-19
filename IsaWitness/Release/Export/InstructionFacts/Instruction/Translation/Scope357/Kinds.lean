/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Translation.Scope357.Kinds

public section
namespace IsaWitness.Release.Export.InstructionFacts.Instruction.Translation.Scope357
open IsaWitness.Std
open IsaWitness.Forms.Table.SeeCleanData
open IsaWitness.Release.Instruction.Translation.Scope357
set_option autoImplicit false
set_option maxRecDepth 20000

export _root_.IsaWitness.Release.Instruction.Translation.Scope357 (ordinary_calls)

open IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

/-- BRK #0 exercises the call branch and its argument obligation at entry. -/
theorem brkCoverage :
    let f : Form := .brk_aarch64_instrs_system_exceptions_debug_breakpoint
    let p := Prog.call (fun _ => .exc (.softwareBreakpoint 0#16)) (fun _ => .done)
    ∃ d : FormData f, fullData f = some d ∧ f ∉ special ∧ p.Calls d.calls ∧
      ∀ {G : Regs → Prop}, p.CallArgs @LandScopeQ357S G := by
  intro f p
  have present : (fullData f).isSome := by decide +kernel
  have hd := (Option.some_get present).symm
  have h : f ∉ special := by decide +kernel
  have hc : p.Calls ((fullData f).get present).calls := by
    refine .call (fun _ => ?_) (fun _ => .done)
    exact List.Mem.head _
  exact ⟨_, hd, h, hc, ordinary_calls hd h hc⟩

theorem ordinaryCallWitness :
    ∃ (f : Form) (d : FormData f), fullData f = some d ∧ f ∉ special ∧
      ∃ p : Prog, p.Calls d.calls := by
  obtain ⟨d, hd, h, hc, _⟩ := brkCoverage
  exact ⟨_, d, hd, h, _, hc⟩

end IsaWitness.Release.Export.InstructionFacts.Instruction.Translation.Scope357
