/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMemoryFinishOk
public import IsaWitness.Chip.GB10.St1bBiFinishFrame
public import IsaWitness.Chip.GB10.St1bBiEmptyOutcome
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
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
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- Successful immediate stores preserve the register file after SEE.
With the predicate clear and a general register base they preserve memory. -/
theorem gb10_st1bBi_stage_one_idle {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (z : State) (ran : (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () z) :
    z.regs = Register.SEE.set st1bBi.seeIndex s.regs ∧
      (x.rn.toNat ≠ 31 →
       pValue (pg x) (St1bBiRegistry.predicateSize (lengthAt s.regs).toNat) s.regs = 0 →
       z.mem = s.mem) := by
  have encAt (u : State) (hr : u.regs = Register.SEE.set st1bBi.seeIndex s.regs) :
      ThisInstrA64 u.regs := by
    rw [hr]
    exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  obtain ⟨_,u,hr,hm,ph,good⟩ := sve_memory_finish_ok st1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ y hy my py => st1bBi_finish_taken x _ y (by rw [hy]; exact ready.aarch64)
      py (encAt y hy) (by rw [hy]; exact matched) ram mem inv hy my) z ran
  have regs := st1bBi_finish_frame x _ u (by rw [hr]; exact ready.aarch64)
    ph (encAt u hr) (by rw [hr]; exact matched) ram mem inv hr hm z good
  refine ⟨regs.trans hr,?_⟩
  intro hBase hMask
  obtain ⟨v,hv,vm,_⟩ := St1bBiRegistry.empty_finish_safe x (lengthAt s.regs).toNat u ph
    (.inl hBase) (by rw [hr]; exact hMask)
  rw [good] at hv
  cases hv
  exact vm.trans hm

theorem gb10_st1bBi_stage_one_frame {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some st1bBiKey)
    (ready : Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (z : State) (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    z.regs = Register.SEE.set st1bBi.seeIndex s.regs := by
  have hit := (sve_selected_word q st1bBi (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := Forms.Sve.St1bBi.encode_onto q.word hit.2
  rw [← eq] at ran
  exact (gb10_st1bBi_stage_one_idle x s ready phase latch matched ram mem inv z ran).1

end IsaWitness.Chip.GB10
end
