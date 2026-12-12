/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiActiveNext
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.Forms.Sve.Bytes
public theorem st1bBi_stage_one_byte :
    let w := 0xe400e000#32
    ∃ (s sF sX t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (drawn : __InstrEnc × BitVec 32) (q : Query),
      q.word = w ∧ (decoder Empty).select q = some st1bBiKey ∧
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      zValue 0 8 sX.regs = 123#8 ∧ ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        ∃ u final, PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
          (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
          final.mem = sX.mem.insert 0x20000 (zValue 0 8 sX.regs) ∧
          final.mem.get? 0x20000 = some (zValue 0 8 sX.regs) := by
  intro w
  obtain ⟨s,sF,sX,t,c,acc,drawn,q,eq,sel,H,mem,matched,_,_,view,reach,byte,executeAll⟩ :=
    st1bBi_active_next
  refine ⟨s,sF,sX,t,c,acc,drawn,q,eq,sel,H,mem,matched,view,reach,byte,?_⟩
  intro real _
  obtain ⟨ok,u,final,retired,done,_,top,written,read⟩ := executeAll real
  exact ⟨ok,u,final,retired,done,top,written,read⟩

end IsaWitness.Chip.GB10
