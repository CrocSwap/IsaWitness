/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MachineView
public import IsaWitness.Release.TwoRun.CalleeSummary.TreeInverse
import IsaWitness.Release.Export.SveV1.Step

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
set_option autoImplicit false
set_option maxRecDepth 20000

private def check (c : Cfg) : Bool :=
  !c.tbi && prefixAt c.tableBase0 == 0 &&
  tabs.all fun p => slots.all fun a =>
    !(decide (p.2 ≤ a ∧ a < p.2 + 4096)) ||
    (let d := (readDesc b c.ee a).toNat
     prefixAt (if p.1 < 3 then c.nextTable d else c.leafBase 3 d) ==
       prefixAt p.2 * 512 + (a - p.2) / 8)

private theorem checked : (cfgAt stA 0#64).any check := by decide +kernel

theorem wna (r : BitVec 64 × Nat) (hr : r ∈ Example.e.stores) :
    WriteNoAlias (seeReset stA) r.1 r.2 := by
  rw [reset]
  refine TreeInverse.noAlias prefixAt stA layout ?_ ?_ r.1 r.2
    (fun j hj => (data r (List.mem_append_right _ hr) j hj).1)
  · exact (show ∀ p ∈ tabs, ∀ q ∈ leaves, p.2 ≠ q by
      intro p hp q hq
      have := tabs_lt p hp
      have h : ∀ a ∈ leaves, 0x20000 ≤ a := by decide
      have := h q hq
      omega)
  intro x pa c alt attrs ng gp lo hc ha ok
  have h := checked
  rw [← cfgAt_sameVARange stA x 0#64 (lo.trans (by decide)),hc] at h
  change check c = true at h
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,List.all_eq_true,
    Bool.or_eq_true,decide_eq_false_iff_not] at h
  obtain ⟨⟨nt,root⟩,all⟩ := h
  refine TreeInverse.decode (layout x c hc) prefixAt ?_ root nt lo ha ok
  intro p hp a h1 h2 h8 hv
  rw [mem] at hv ⊢
  by_cases hs : a ∈ slots
  · exact (all p hp a hs).resolve_left (fun hn => hn ⟨h1,h2⟩)
  · have := tabs_lt p hp
    rw [readDesc_off h8 (by omega) hs] at hv
    cases hv

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
