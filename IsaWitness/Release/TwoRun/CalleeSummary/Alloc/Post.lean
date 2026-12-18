/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Result
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Owner
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Agreement
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Mirror
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.GAt
public import IsaWitness.Release.Export.SeeResetView
/-! Transport the exact 27-step machine result to every low heap reading. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export.CalleeSummary.Alloc Rep
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
set_option autoImplicit false
variable {α : Type} {heap : Heap α} {root : Root} {caller : List Root} {pg : Page}
  {rest : List Page} {spec : ScalarCtor α} {M : Mach} {sp tls base : BitVec 64}
  {tail : List (BitVec 64)}

theorem bytes_after (he : Entry heap root caller pg rest spec M sp tls)
    (ha : pg.active = base :: tail) {x : BitVec 64}
    (hx : bytesOf' (heap.allocateAtHead pg rest base tail spec) x) : bytesOf' heap x := by
  obtain ⟨rel, -, -, pages, usable, -⟩ := he
  have pm : pg ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have bm : base ∈ pg.blocks := (rel.pages pg pm).partition.mem_iff.mp (by simp [ha])
  rcases hx with ⟨c, hc, h⟩ | ⟨p, hp, h⟩ | h
  · rcases List.mem_cons.mp hc with rfl | hc
    · change InRegion base spec.request.usableBytes x at h
      rw [usable] at h
      exact .inr (.inl ⟨pg, pm, .inr ⟨base, bm, h⟩⟩)
    · exact .inl ⟨c, hc, h⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact .inr (.inl ⟨pg, pm, h⟩)
    · exact .inr (.inl ⟨p, by rw [pages]; exact List.mem_cons_of_mem _ hp, h⟩)
  · exact .inr (.inr h)

variable [IsaWitness.ModelIface.Step.StepFacts]

theorem allocated_at (α : Type) {lb : BitVec 64} {s t : State} (hok : (chosen lb s).Ok)
    (hf : Inv (chosen lb s) s 27 t) : AllocatedX α s t := by
  intro heap root caller pg rest spec m low mir he
  have eq : chosen lb s = reading (machOf s m) s.regs.SP_EL0 (tpidr s) (el0ReadByte? s) lb
      := by
    apply reading_agree he
    intro x hx
    simp only [mir x hx]
    rfl
  rw [eq] at hok hf
  have h0 := hf.gpr
  have out := congrArg (fun g : Vector (BitVec 64) 31 => g[0]) h0
  simp only [Ent.g27_0] at out
  have nz := hok.warm
  have en := he
  obtain ⟨rel, roots, -, pages, -, -, -, -, sel, -⟩ := en
  have pm : pg ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have head := (rel.pages pg pm).activeHead
  simp only [reading, sel, head] at out nz
  obtain ⟨tail, active⟩ : ∃ tail, pg.active = t.regs.gpr[0] :: tail := by
    cases h : pg.active with
    | nil => rw [h] at nz; exact False.elim (nz rfl)
    | cons a tail => rw [h, List.headD_cons] at out; exact ⟨tail, by rw [out]⟩
  refine ⟨tail, active, fun x hx => low x (bytes_after he active hx), ?_, ?_,
    owner_frame he active hok.spLo.1, ?_, ?_, ?_⟩
  · intro x hx
    have old := bytes_after he active hx
    rw [← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset, hf.view x (low x old)]
    exact mirror27 hok (mir x old)
  · refine certificate he active hok.spLo.1 rfl rfl ?_
    intro i hi
    change t.regs.gpr[i.val] = s.regs.gpr[i.val]
    rw [h0, Ent.g27_hi _ _ hi.1 i.isLt]
    rfl
  · intro h
    obtain ⟨c, hc, eqc⟩ := List.mem_map.mp h
    exact (Nat.ne_of_lt (rel.objectFresh c hc)) eqc
  · exact fun _ hc => List.mem_cons_of_mem _ hc
  · intro r hr
    apply List.mem_cons_of_mem
    rw [roots]
    exact List.mem_cons_of_mem _ hr

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
