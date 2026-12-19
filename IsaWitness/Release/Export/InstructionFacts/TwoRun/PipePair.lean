/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.PairAlignedHalves
import IsaWitness.ModelIface.Step.Export.TwoRunCycle
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.PipePairDefs
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedPair
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedTable
public import IsaWitness.Release.TwoRun.InScopeOwn
public import IsaWitness.Release.TwoRun.LdpScope
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.LdpScope
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start config loadScope loadAcc)
set_option autoImplicit false
set_option maxRecDepth 20000
private theorem pipeCfg (va : BitVec 64) : cfgAt piped va = cfgAt start16 va := by
  letI := IsaWitness.Std.SveV1.stepSupplier
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  have hd : ∀ l ∈ ArchFacts.translationControlLocs,
      (Loc.bBitVec_32 ._EDSCR).overlaps l = false := by decide
  apply IsaWitness.Export.C2.cfgAtControlLocal
  intro l hl
  exact hA.agree_of_frames IsaWitness.ModelIface.Step.TwoRun.pipe_frames
    (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact hd l hl)
    start16.regs l (List.mem_singleton_self l)

theorem cfgMapped : cfgAt start16 0#64 = some config :=
  (cfgAt_with_mem start start16.mem 0#64).trans loadScope.cfg

theorem cfgPiped : cfgAt piped 0#64 = some config := (pipeCfg _).trans cfgMapped

private theorem okPiped : AccRegsOk piped.regs := accRegsOk_start


theorem readyPiped : LoadReady (fun _ => True) piped := by
  have h := el20State_noBti_loadTableInv.2
  exact ⟨fun _ _ _ _ _ _ _ _ => trivial, h.el20 piped h.baseline, h.mde, h.hde,
    h.tlbOff, h.rmeOff, h.memPrem piped h.baseline, h.abortReady piped h.baseline⟩

theorem alignedPiped : AlignedInScopeAtP 0#64 16 true piped := by
  letI := IsaWitness.Std.SveV1.stepSupplier
  have h := readyPiped
  have hx := h.abortReady.phase
  have hq : Mem.Store.inQuantity16 0#64 16 := by unfold Mem.Store.inQuantity16; decide
  refine ⟨by decide, fun D r hr => ?_⟩
  obtain ⟨c, hi, hb⟩ := (pairedTagged.2 D r hr).1 hq
  have he := Option.some.inj (hi.cfg.symm.trans cfgMapped)
  subst c
  refine ⟨config, ?_, hb⟩
  exact InScopeOwn.inScope_of_own hi (pipeCfg _)
    (IsaWitness.ModelIface.Step.Export.GprsScope.regime_of_cfgAt
      ((pipeCfg _).trans cfgMapped) h.el20) rfl rfl hx hx.1.off h.rmeOff
    okPiped.1

theorem alignedInputs :
    Mem.Store.isAligned 0#64 8 = true ∧
    (Mem.Store.inQuantity16 0#64 16 → AlignedInScopeAtP 0#64 16 true piped) ∧
    (¬ Mem.Store.inQuantity16 0#64 16 →
      AlignedInScopeAtP 0#64 8 true piped ∧
      AlignedInScopeAtP (Sail.BitVec.addInt 0#64 ((16 / 2 : Nat) : Int)) 8 true piped) :=
  ⟨by decide, fun _ => alignedPiped,
    fun h => False.elim (h (by unfold Mem.Store.inQuantity16; decide))⟩

theorem scope : LdpScope (fun _ => True) 0#64 piped :=
  ⟨readyPiped, okPiped, PairAlignedHalves.pairAligned_of_aligned
    alignedInputs.1 alignedInputs.2.1 alignedInputs.2.2⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
