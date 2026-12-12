/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrStageOnePc
import all IsaWitness.Chip.GB10.St1bBrStageOnePc
import IsaWitness.Std.Forms.Sve.St1bBr.Binding
import IsaWitness.Std.Forms.Sve.St1bBr.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof

theorem gb10_st1bBr_decode_flags {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some st1bBrKey)
    (ready : Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  have active := (sve_selected_word q st1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  have args (u : State) (hr : u.regs = Register.SEE.set st1bBr.seeIndex s.regs) :
      u.regs.PSTATE.nRW = 0#1 ∧ ThisInstrA64 u.regs ∧ MatchesChipFull gb10 u.regs := by
    rw [hr]
    exact ⟨ready.aarch64,thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch),matched⟩
  obtain ⟨_,u,hr,hm,ph,ok⟩ := sve_memory_finish_ok st1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) ram mem inv
    (fun _ u r m p => st1bBr_finish_taken x _ u (args u r).1 p (args u r).2.1
      (args u r).2.2 ram mem inv r m) z ran
  obtain ⟨ha,enc,mt⟩ := args u hr
  rw [st1bBr_finish_frame x _ u ha ph enc mt ram mem inv hr hm z ok]
  rw [hr]
  exact ⟨rfl,rfl,rfl,rfl⟩

end IsaWitness.Chip.GB10
end
