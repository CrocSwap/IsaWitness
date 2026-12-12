/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.Ld1bBiTakenPost
public import IsaWitness.Chip.GB10.SveSparseLoadTerminal
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Chip.GB10.Ld1bBiDrawCut
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveFirstLoadFault
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Forms.Sve.Ld1bBi
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

public theorem late_fault_terminal (s : State) (sr : s.regs = (dispatched 0x25 4094).regs)
    (sm : s.mem = (start 0x25 4094).mem) (se : s.events = (start 0x25 4094).events) :
    ∃ t, (finish fields 128).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ BttNotReset t.regs ∧ t.mem = s.mem ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some 4094,1,false)] := by
  obtain ⟨u,a,d,i,hr,hm,he,hq,go⟩ := finish_to_load 0x25 4094 (by decide) s sr sm se
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  obtain ⟨t,bad,ep,bt,kept,pre,tr⟩ := sve_sparse_load_terminal (same_cfg _ _ hr) hm ha (ram _ _ hr hm)
    (mem _ _ hr) (inv _ _ hr []) hq (address 0 16 4094#64) (by decide) (by decide) 0 d i
    (by rw [hr]; exact thisInstrA64_iff.2 (thisInstrA64_iff.1 (transfer_ready 0x25 4094).2.1))
    (by rw [hr]; exact (transfer_ready 0x25 4094).2.2.1)
  have ev := he.trans se.symm
  refine ⟨t,go.trans bad,ep,bt,kept.trans (hm.trans sm.symm),(EventsPrefix.of_eq ev).trans pre,?_⟩
  unfold eventDelta at tr ⊢
  rw [ev] at tr
  exact tr

public theorem late_fault_post : ExactTransferPost fields (start 0x25 4094) := by
  apply taken_transfer_post
  intro t hr hm he
  obtain ⟨z,h,ep,bt,_⟩ := late_fault_terminal t hr hm he
  exact ⟨z,h,ep,bt⟩

end IsaWitness.Chip.GB10.Ld1bRegistry
