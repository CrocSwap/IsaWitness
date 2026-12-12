/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Whilelo.Fields
public import IsaWitness.Chip.GB10.WhileloByteDecode
public import IsaWitness.Chip.GB10.SveRetiredRegs
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.SveDecodeOk
public import IsaWitness.Chip.GB10.SveTopOutcome
public import IsaWitness.Chip.GB10.SveWordWitness
public import IsaWitness.Chip.GB10.SveLibcSelect

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- Both mapped WHILELO examples compare against zero. The written low 16 bits
of P0 or P1 remain zero through the retired event and the epilogue. -/
public theorem whilelo_stage_one_final (w : BitVec 32) (pd : Fin 16)
    (site : (w = 0x25221fe0#32 ∧ pd = 0) ∨ (w = 0x25221cc1#32 ∧ pd = 1)) :
    ∃ (s sF sX t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (drawn : __InstrEnc × BitVec 32) (q : Query),
      q.word = w ∧ (decoder Empty).select q = some whileloKey ∧
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      t.regs._P[pd].setWidth 16 = 0#16 ∧ ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        ∃ u final, PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
          (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧ final.regs._P[pd].setWidth 16 = 0#16 := by
  obtain ⟨q,eq,sel⟩ : ∃ q : Query, q.word = w ∧ (decoder Empty).select q = some whileloKey := by
    rcases site with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1b98) (w := 0x25221fe0#32)
        (k := whileloKey) (by simp)
      exact ⟨q,eq,sel⟩
    · obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1b9c) (w := 0x25221cc1#32)
        (k := whileloKey) (by simp)
      exact ⟨q,eq,sel⟩
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,init⟩ :=
    sve_word_initial w (by rcases site with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel)
  obtain ⟨t,bits,dec⟩ : ∃ t : State, t.regs._P[pd].setWidth 16 = 0#16 ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc w : SailM Unit) sX = .ok () t := by
    rcases site with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact whilelo_byte_decode 31 0 (.inl rfl) H reach init
    · exact whilelo_byte_decode 6 1 (.inr rfl) H reach init
  refine ⟨s,sF,sX,t,c,acc,drawn,q,eq,sel,H,mem,matched,view,reach,bits,?_⟩
  intro real _
  have ok := sve_decode_ok (sve_fetch_frame H reach mem).1 (dec real sX.regs._PC.toNat)
  obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q eq matched ok
  have ready := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
  rw [ok,cycleOutcomeReady_ok_iff] at ready
  refine ⟨ok,u,final,retired,done,top,?_⟩
  rw [(sve_retired_regs ready retired done).2.1]
  exact bits

end IsaWitness.Chip.GB10
