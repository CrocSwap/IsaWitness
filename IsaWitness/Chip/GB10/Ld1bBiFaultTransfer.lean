/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiDrawCut
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveFirstLoadFault
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Forms.Sve.Ld1bBi
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

/-- All draw states reaching this finish fault at VA 4096 before any data event. -/
public theorem fault_transfer (s : State) (sr : s.regs = (dispatched 1 4096).regs)
    (sm : s.mem = (start 1 4096).mem) (se : s.events = (start 1 4096).events) :
    ∃ t, (finish fields 128).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.mem = s.mem ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨u,a,d,i,hr,hm,he,hq,go⟩ := finish_to_load 1 4096 (by decide) s sr sm se
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  obtain ⟨t,bad,kept,pre,tr⟩ := first_load_preserved (same_cfg _ _ hr) hm ha (ram _ _ hr hm)
    (mem _ _ hr) (inv _ _ hr []) hq (address 0 16 4096#64) (by decide) 0 d i
  have ev := he.trans se.symm
  refine ⟨t,go.trans bad,kept.trans (hm.trans sm.symm),(EventsPrefix.of_eq ev).trans pre,?_⟩
  unfold eventDelta at tr ⊢
  rw [ev] at tr
  exact tr

end IsaWitness.Chip.GB10.Ld1bRegistry
