/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbSiteDecode
public import IsaWitness.Chip.GB10.SveSiteReady
import IsaWitness.Chip.GB10.SveRetiredUser
import IsaWitness.Chip.GB10.SveRetiredRegs
import IsaWitness.Chip.GB10.CntbStageOneCycle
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

/-- The mapped CNTB X6, ALL word writes 16 in the decoder and retires. -/
public theorem cntb_site_retired :
    let w := 0x0420e3e6#32
    ∃ (s sF sX t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (drawn : __InstrEnc × BitVec 32) (q : Query),
      q.word = w ∧ (decoder Empty).select q = some cntbKey ∧
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      s.regs._PC = 0x0100000000000000#64 ∧ sX.mem = s.mem ∧
      s.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with _PC := 0x0100000000000000#64 } ∧
      t.regs.gpr[6] = 16#64 ∧ ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        ∃ u final, PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
          (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
          final.regs.PSTATE.EL = EL0 ∧ final.regs.gpr[6] = 16#64 ∧
          final.regs._PC = 0x0100000000000004#64 := by
  intro w
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1b8c) (w := 0x0420e3e6#32)
    (k := cntbKey) (by simp)
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,pc,same,init⟩ :=
    sve_site_ready 0x0420e3e6#32 (by decide +kernel)
  obtain ⟨t,x6,dec⟩ := cntb_site_decode H reach init
  refine ⟨s,sF,sX,t,c,acc,drawn,q,eq,sel,H,mem,matched,view,reach,pc,same,init,x6,?_⟩
  intro real _
  have ok := sve_decode_ok (sve_fetch_frame H reach mem).1 (dec real sX.regs._PC.toNat)
  obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q eq matched ok
  have out := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1
  have user := sve_retired_user out ok retired done
  have live := out.2.2
  rw [ok,cycleOutcomeReady_ok_iff] at live
  refine ⟨ok,u,final,retired,done,top,user,?_,?_⟩
  · rw [(sve_retired_regs live retired done).1]
    exact x6
  · have next := (gb10_cntb_stage_one_cycle (base := 0x0100000000000000 - 0xa1b8c)
      H matched (by rw [pc]; decide +kernel) view (.inl (by rw [pc]; decide +kernel)) top user).1
    rw [next,pc]
    rfl

end IsaWitness.Chip.GB10
