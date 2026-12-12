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

public theorem first_fault_terminal (s : State) (sr : s.regs = (dispatched 1 4096).regs)
    (sm : s.mem = (start 1 4096).mem) (se : s.events = (start 1 4096).events) :
    ∃ t, (finish fields 128).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ BttNotReset t.regs ∧ t.mem = s.mem ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨u,a,d,i,hr,hm,he,hq,go⟩ := finish_to_load 1 4096 (by decide) s sr sm se
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  obtain ⟨t,bad,ep,bt,kept,pre,tr⟩ := first_load_terminal (same_cfg _ _ hr) hm ha (ram _ _ hr hm)
    (mem _ _ hr) (inv _ _ hr []) hq (address 0 16 4096#64) (by decide) 0 d i
    (by rw [hr]; exact thisInstrA64_iff.2 (thisInstrA64_iff.1 (transfer_ready 1 4096).2.1))
    (by rw [hr]; exact (transfer_ready 1 4096).2.2.1)
  have ev := he.trans se.symm
  refine ⟨t,go.trans bad,ep,bt,kept.trans (hm.trans sm.symm),(EventsPrefix.of_eq ev).trans pre,?_⟩
  unfold eventDelta at tr ⊢
  rw [ev] at tr
  exact tr

public theorem first_fault_post : ExactTransferPost fields (start 1 4096) := by
  apply taken_transfer_post
  intro t hr hm he
  obtain ⟨z,h,ep,bt,_⟩ := first_fault_terminal t hr hm he
  exact ⟨z,h,ep,bt⟩

public theorem first_fault_release {real : Type} [SailReal real] :
    (decoder Empty).select query = some ld1bBiKey ∧
    (∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e query.word (start 1 4096)) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) (start 1 4096) ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) (start 1 4096) := by
  exact selected_transfer 1 4096 first_fault_post

end IsaWitness.Chip.GB10.Ld1bRegistry
