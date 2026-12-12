/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.St1bBiFinishLevel
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.St1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.St1bBi.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.St1bBiEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBi.Binding
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof

theorem gb10_st1bBi_handler_level {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some st1bBiKey)
    (ready : Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    (hTaken : IsExceptionTaken ex = true) (hBase : (q.word.extractLsb' 5 5).toNat ≠ 31) :
    z.regs.PSTATE.EL ≠ EL0 := by
  have rowMem : (⟨st1bBiKey,st1bBi⟩ : Pattern model) ∈ patterns := by exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
  obtain ⟨active,_⟩ := sve_selected_word q st1bBi rowMem sel ready
  obtain ⟨x,eq⟩ := Forms.Sve.St1bBi.encode_onto q.word active.2
  rw [← eq] at ran hBase
  rw [field_rn] at hBase
  refine sve_memory_level st1bBi (encode x) s ready phase latch matched (k := finish x)
    (invalid := false) (binding x) (decode_eq x) ram mem inv ?_ ex z ran hTaken
  intro _ u hr hm ph err t bad
  have enc : ThisInstrA64 u.regs := by
    rw [hr]
    exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; exact ready.aarch64
  have mt : MatchesChipFull gb10 u.regs := by rw [hr]; exact matched
  exact ⟨st1bBi_finish_taken x _ u ha ph enc mt ram mem inv hr hm err t bad,
    st1bBi_finish_level x _ u ha ph enc mt ram mem inv hr hm err t bad hBase⟩

end IsaWitness.Chip.GB10
end
