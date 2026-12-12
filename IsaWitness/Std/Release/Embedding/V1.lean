/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Embedding.StatementV1
import IsaWitness.Std.Release.Embedding.EffectsV1
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
namespace IsaWitness.Std.Release.Embedding
open IsaWitness.Std.Release IsaWitness.Std.Cycle
private abbrev embRegs (r : Regs) (w : BitVec 32) : Regs := embedReg.set w r

private theorem embRegs_sec (r : Regs) (w : BitVec 32) (h : SecurityEncodingValid r) :
    SecurityEncodingValid (embRegs r w) := by
  unfold SecurityEncodingValid effectiveSCR_EL3_NS rmeEL3 at *
  exact h

private theorem embRegs_impl (r : Regs) (w : BitVec 32) (h : ImplementationParametersWellFormed r) :
    ImplementationParametersWellFormed (embRegs r w) := by
  unfold ImplementationParametersWellFormed at *
  exact h

private theorem embRegs_census (r : Regs) (w : BitVec 32) (h : CensusReady r) : CensusReady (embRegs r w) := by
  obtain ⟨a, b, c, d, e, f, ⟨g1, g2, g3, g4⟩⟩ := h
  refine ⟨a, b, c, d, e, f, ⟨g1, ?_, g3, g4⟩⟩
  unfold MairEncodingsWellFormed MairByteOk at *
  exact g2

/-- **Frame**: the chip premises do not read the three instruction setup registers. -/
private theorem chip_frame (s : State) (w : BitVec 32) (h : ChipPremises s) :
    ChipPremises { s with regs := embRegs s.regs w } where
  aa64el0 := h.aa64el0
  noAArch32Above := h.noAArch32Above
  implementationParameters := embRegs_impl _ w h.implementationParameters
  securityEncoding := embRegs_sec _ w h.securityEncoding
  census := embRegs_census _ w h.census
  intCfg := by
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b, c, d⟩ := h.intCfg
    exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, embRegs_impl _ w a9⟩, b, c, d⟩
  nonSecure := by
    obtain ⟨a, b, c⟩ := h.nonSecure
    exact ⟨a, b, c⟩
  gcsEnRes0 := h.gcsEnRes0
  ls64Dep := h.ls64Dep
  noMteStoreOnly := h.noMteStoreOnly
  mte4PAuth2 := h.mte4PAuth2
  el3SysTrapRes0 := h.el3SysTrapRes0

private theorem software (r : Regs) (w : BitVec 32) (h : KernelMaintainedCfg r) : KernelMaintainedCfg (embRegs r w) := by
  refine ⟨?_, h.edscrNonDebug, ?_, h.e0pd1⟩
  · have ha := h.atoms
    simp only [Ctx.Holds, kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ha ⊢
    exact ha
  · exact h.mair

private theorem data (s : State) (w : BitVec 32) (h : DataMemoryBacked s)
    (cfgAt_Emb : ∀ va, cfgAt {s with regs := embRegs s.regs w} va = cfgAt s va)
    (bigEndian_Emb : ∀ k, runVal (BigEndian k) {s with regs := embRegs s.regs w} = runVal (BigEndian k) s) :
    DataMemoryBacked {s with regs := embRegs s.regs w} where
  cfg := fun va => by rw [cfgAt_Emb]; exact h.cfg va
  walkBacked := fun va c hc => h.walkBacked va c ((cfgAt_Emb va).symm.trans hc)
  pageBacked := fun va c hc => h.pageBacked va c ((cfgAt_Emb va).symm.trans hc)
  tablesProtected := by
    intro va c hc a hf hw alt ha pa attrs nG gp he v c' hc'
    exact h.tablesProtected va c ((cfgAt_Emb va).symm.trans hc) a hf hw alt ha pa attrs nG gp he v c'
      ((cfgAt_Emb v).symm.trans hc')
  littleEndian := fun k => (bigEndian_Emb k).trans (h.littleEndian k)

private theorem os (s : State) (w : BitVec 32) (h : OsMaintainedPremises s) :
    OsMaintainedPremises { s with regs := embRegs s.regs w } := by
  obtain ⟨hd, hm, hc, he⟩ := setupEffects s w h.debugOff h.memCfg
  refine ⟨software _ w h.software, hd, h.catchQuiet, ⟨h.cycleReady.emulatorOff, h.cycleReady.edesrZero⟩,
    ?_, hm, h.pmuUserOff, h.noStep, data s w h.dataBacked hc he⟩
  obtain ⟨⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩,b,c⟩ := h.syncCfg
  exact ⟨⟨a1,a2,a3,a4,a5,a6,a7,a8,embRegs_impl _ w a9⟩,b,c⟩

public theorem _root_.IsaWitness.Std.Release.instructionSetupV1 : InstructionSetupV1 :=
  fun s w hc ho => ⟨chip_frame s w hc, os s w ho⟩

end IsaWitness.Std.Release.Embedding
end
