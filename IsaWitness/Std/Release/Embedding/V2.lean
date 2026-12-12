/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Embedding.StatementV2
import IsaWitness.Std.Release.Embedding.V1
import IsaWitness.Std.Release.Embedding.EffectsV2
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
namespace IsaWitness.Std.Release.Embedding

private theorem software (r : Regs) (gp : Bool) (h : KernelMaintainedCfg r) :
    KernelMaintainedCfg (Register.InGuardedPage.set gp r) := by
  refine ⟨?_, h.edscrNonDebug, h.mair, h.e0pd1⟩
  have ha := h.atoms
  simp only [Ctx.Holds, kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at ha ⊢
  exact ha

private theorem chip (s : State) (gp : Bool) (h : ChipPremises s) :
    ChipPremises {s with regs := Register.InGuardedPage.set gp s.regs} := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h.census
  have hc : CensusReady (Register.InGuardedPage.set gp s.regs) := by
    obtain ⟨p, q, r, t⟩ := g
    exact ⟨a, b, c, d, e, f, ⟨p, q, r, t⟩⟩
  cases h
  constructor <;> assumption

private theorem os (s : State) (gp : Bool) (h : OsMaintainedPremises s) :
    OsMaintainedPremises { s with regs := Register.InGuardedPage.set gp s.regs } := by
  obtain ⟨hd, hm, hc, he⟩ := guardEffects s gp h.debugOff h.memCfg
  refine ⟨software _ gp h.software, hd, h.catchQuiet, ⟨h.cycleReady.emulatorOff, h.cycleReady.edesrZero⟩,
    h.syncCfg, hm, h.pmuUserOff, h.noStep, ?_⟩
  have hb := h.dataBacked
  refine ⟨fun va => by rw [hc]; exact hb.cfg va, ?_, ?_, ?_, fun k => (he k).trans (hb.littleEndian k)⟩
  · exact fun va c hcfg => hb.walkBacked va c ((hc va).symm.trans hcfg)
  · exact fun va c hcfg => hb.pageBacked va c ((hc va).symm.trans hcfg)
  · intro va c hcfg a hf hw alt ha pa attrs nG gp' ho v c' hv
    exact hb.tablesProtected va c ((hc va).symm.trans hcfg) a hf hw alt ha pa attrs nG gp' ho v c'
      ((hc v).symm.trans hv)

/-- First install the word and reset branch flags, then record the fetch result. -/
public theorem _root_.IsaWitness.Std.Release.instructionSetupV2 : InstructionSetupV2 := by
  intro s w gp hc ho
  obtain ⟨hc', ho'⟩ := instructionSetupV1 s w hc ho
  exact ⟨chip _ gp hc', os _ gp ho'⟩

end IsaWitness.Std.Release.Embedding
