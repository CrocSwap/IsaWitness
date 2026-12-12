/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRetiredRegs
public import IsaWitness.Chip.GB10.CntbStageOneRetired
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.SveTopOutcome
public import IsaWitness.Chip.GB10.SveLibcSelect

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- The mapped CNTB X6, ALL word writes 16 at decode and keeps that value through retirement. -/
public theorem cntb_stage_one_final :
    let w := 0x0420e3e6#32
    ∃ (s sF sX t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (drawn : __InstrEnc × BitVec 32) (q : Query),
      q.word = w ∧ (decoder Empty).select q = some cntbKey ∧
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      t.regs.gpr[6] = 16#64 ∧ ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        ∃ u final, PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
          (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧ final.regs.gpr[6] = 16#64 := by
  intro w
  obtain ⟨s,sF,sX,t,c,acc,drawn,q,eq,sel,H,mem,matched,view,reach,x6,receipt⟩ := cntb_stage_one_retired
  refine ⟨s,sF,sX,t,c,acc,drawn,q,eq,sel,H,mem,matched,view,reach,x6,?_⟩
  intro real _
  obtain ⟨dec,u,final,pmu,done,top⟩ := receipt real
  have ready := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
  rw [dec,cycleOutcomeReady_ok_iff] at ready
  refine ⟨dec,u,final,pmu,done,top,?_⟩
  rw [(sve_retired_regs ready pmu done).1]
  exact x6

end IsaWitness.Chip.GB10
