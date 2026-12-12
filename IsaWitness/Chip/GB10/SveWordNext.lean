/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMappedNext
public import IsaWitness.Chip.GB10.SveWordMapped
public import IsaWitness.Chip.GB10.WhileloStageOneDecode
public import IsaWitness.Chip.GB10.Ld1bBiActiveNext
public import IsaWitness.Chip.GB10.Ld1bBiIdleNext
public import IsaWitness.Chip.GB10.St1bBiActiveNext
public import IsaWitness.Chip.GB10.St1bBiIdleNext
public import IsaWitness.Chip.GB10.CntbStageOneDecode
public import IsaWitness.Chip.GB10.SveDecodeOk
public import IsaWitness.Chip.GB10.SveTopOutcome
public import IsaWitness.Chip.GB10.SveWordWitness
public import IsaWitness.Chip.GB10.SveLibcSelect

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

/-- Each of the seven distinct stage-one words has its own mapped
cycle at PC zero that reaches the decoder, retires and ends at PC four. -/
public theorem sve_word_next (w : BitVec 32)
    (hw : w ∈ [0x0420e3e6#32,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401]) :
    ∃ (s sF sX t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (drawn : __InstrEnc × BitVec 32),
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      s.regs._PC = 0#64 ∧ fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        ∃ u final, PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
          final.regs._PC = 4#64 ∧ (__TopLevel (real := real) () : SailM Unit) s = .ok () final := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,pc,_,init⟩ :=
      sve_word_mapped 0x0420e3e6#32 (by decide +kernel)
    obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1b8c) (w := 0x0420e3e6#32)
      (k := cntbKey) (by simp)
    obtain ⟨t,_,dec⟩ := cntb_stage_one_decode H reach init
    refine ⟨s,sF,sX,t,c,acc,drawn,H,mem,matched,pc,view,reach,?_⟩
    intro real _
    have ok := sve_decode_ok (sve_fetch_frame H reach mem).1 (dec real sX.regs._PC.toNat)
    obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q eq matched ok
    have next := sve_mapped_next H reach matched mem q eq sel (.inl rfl) ok retired done
    exact ⟨ok,u,final,retired,done,by rw [next,pc]; rfl,top⟩
  · obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,pc,_,init⟩ :=
      sve_word_mapped 0x25221fe0#32 (by decide +kernel)
    obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1b98) (w := 0x25221fe0#32)
      (k := whileloKey) (by simp)
    obtain ⟨t,dec⟩ := whilelo_stage_one_decode ⟨0#2,2#5,1#1,31#5,0#4⟩ H reach init
    refine ⟨s,sF,sX,t,c,acc,drawn,H,mem,matched,pc,view,reach,?_⟩
    intro real _
    have ok := sve_decode_ok (sve_fetch_frame H reach mem).1 (dec real sX.regs._PC.toNat)
    obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q eq matched ok
    have next := sve_mapped_next H reach matched mem q eq sel (.inr (.inl rfl)) ok retired done
    exact ⟨ok,u,final,retired,done,by rw [next,pc]; rfl,top⟩
  · obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,pc,_,init⟩ :=
      sve_word_mapped 0x25221cc1#32 (by decide +kernel)
    obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1b9c) (w := 0x25221cc1#32)
      (k := whileloKey) (by simp)
    obtain ⟨t,dec⟩ := whilelo_stage_one_decode ⟨0#2,2#5,1#1,6#5,1#4⟩ H reach init
    refine ⟨s,sF,sX,t,c,acc,drawn,H,mem,matched,pc,view,reach,?_⟩
    intro real _
    have ok := sve_decode_ok (sve_fetch_frame H reach mem).1 (dec real sX.regs._PC.toNat)
    obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q eq matched ok
    have next := sve_mapped_next H reach matched mem q eq sel (.inr (.inl rfl)) ok retired done
    exact ⟨ok,u,final,retired,done,by rw [next,pc]; rfl,top⟩
  · obtain ⟨s,sF,sX,t,c,acc,drawn,_,_,_,_,H,mem,matched,_,pc,view,reach,_,runs⟩ :=
      ld1bBi_active_next
    refine ⟨s,sF,sX,t,c,acc,drawn,H,mem,matched,pc,view,reach,?_⟩
    intro real _
    obtain ⟨ok,u,final,retired,done,next,top,_⟩ := runs real
    exact ⟨ok,u,final,retired,done,next,top⟩
  · obtain ⟨s,sF,sX,t,c,acc,drawn,_,_,_,H,mem,matched,_,pc,view,reach,_,runs⟩ :=
      ld1bBi_idle_next
    exact ⟨s,sF,sX,t,c,acc,drawn,H,mem,matched,pc,view,reach,runs⟩
  · obtain ⟨s,sF,sX,t,c,acc,drawn,_,_,_,H,mem,matched,_,pc,view,reach,_,runs⟩ :=
      st1bBi_active_next
    refine ⟨s,sF,sX,t,c,acc,drawn,H,mem,matched,pc,view,reach,?_⟩
    intro real _
    obtain ⟨ok,u,final,retired,done,next,top,_⟩ := runs real
    exact ⟨ok,u,final,retired,done,next,top⟩
  · obtain ⟨s,sF,sX,t,c,acc,drawn,_,_,_,H,mem,matched,_,pc,view,reach,_,runs⟩ :=
      st1bBi_idle_next
    exact ⟨s,sF,sX,t,c,acc,drawn,H,mem,matched,pc,view,reach,runs⟩

end IsaWitness.Chip.GB10
