/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MachineView

public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
open IsaWitness.Std.Translate IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
open Example
set_option autoImplicit false
variable {tg : Bool}

theorem mirrors : Mirrors (stateFor tg) Example.mem (bytesOf' geom) := by
  intro x hx
  rcases hx with ⟨c,hc,hr⟩ | ⟨p,hp,hr | ⟨b,hb,hr⟩⟩ | ⟨r,hm,hr⟩
  · simp only [geom,List.mem_cons,List.not_mem_nil,or_false] at hc
    subst c
    exact heapBytes _ _ (by decide) x hr
  · simp only [geom,List.mem_cons,List.not_mem_nil,or_false] at hp
    subst p
    exact heapBytes _ _ (by decide) x hr
  · simp only [geom,List.mem_cons,List.not_mem_nil,or_false] at hp
    subst p
    simp only [page,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl <;> exact heapBytes _ _ (by decide) x hr
  · simp only [geom,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact heapBytes _ _ (by decide) x hr

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
