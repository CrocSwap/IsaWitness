/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.SveWordQuiet
import all IsaWitness.Chip.GB10.SveWordStart
import all IsaWitness.Chip.GB10.SveWordReceipt
import all IsaWitness.Chip.GB10.SveWordTranslation
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CycleEventsSat
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open SveWordExample
open S3StoreOkSat.MappedRW (wCfg wAcc)

private theorem sve_word_valid (w : BitVec 32)
    (hw : w ∈ [0x0420e3e6#32,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401]) :
    SveWordExample.valid w = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact quiet0
  · exact quiet1
  · exact quiet2
  · exact quiet3
  · exact quiet4
  · exact quiet5
  · exact quiet6

public theorem sve_word_initial (w : BitVec 32)
    (hw : w ∈ [0x0420e3e6#32,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401]) :
    ∃ (s sF sX : State) (c : Translate.Cfg) (acc : AccessDescriptor) (drawn : __InstrEnc × BitVec 32),
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      s.regs = Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs := by
  obtain ⟨sF,sX,drawn,reach⟩ := receipt w (sve_word_valid w hw)
  exact ⟨st w,sF,sX,wCfg,wAcc,drawn,hyp w,premises w,(vheWitnessMatches (-1)).full,fetch_view w,reach,rfl⟩

public theorem sve_word_witness (w : BitVec 32)
    (hw : w ∈ [0x0420e3e6#32,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401]) :
    ∃ (s sF sX : State) (c : Translate.Cfg) (acc : AccessDescriptor) (drawn : __InstrEnc × BitVec 32),
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w := by
  obtain ⟨s,sF,sX,c,acc,drawn,H,mp,mt,view,reach,_⟩ := sve_word_initial w hw
  exact ⟨s,sF,sX,c,acc,drawn,H,mp,mt,view,reach⟩

end IsaWitness.Chip.GB10
