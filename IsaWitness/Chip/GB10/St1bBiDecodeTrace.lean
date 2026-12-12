/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiFinishCompleted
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

theorem gb10_st1bBi_stage_one_completed {real : Type} [SailReal real] (x : Fields) (byte : width x = 8) (baseOk : x.rn.toNat ≠ 31) (s : State)
    (ready : Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (z : State) (ran : (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () z) :
    let vl := (lengthAt s.regs).toNat
    let m := pValue (pg x) (St1bBiRegistry.predicateSize vl) s.regs
    let src := zValue (zt x) vl s.regs
    let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
    ∃ (y : State) (acc : AccessDescriptor), y.regs = Register.SEE.set st1bBi.seeIndex s.regs ∧ y.mem = s.mem ∧ SveByteWriteQ y 1 acc ∧
      Completed (fun i => Mem_set (addr i) 1 acc (lowByte src (width x) i))
        ((List.range' 0 (lanes x vl)).filter fun i => Mask.active m (width x) i) y z := by
  have encAt (u : State) (hr : u.regs = Register.SEE.set st1bBi.seeIndex s.regs) :
      ThisInstrA64 u.regs := by
    rw [hr]
    exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  obtain ⟨_,u,hr,hm,ph,good⟩ := sve_memory_finish_ok st1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ y hy my py => st1bBi_finish_taken x _ y (by rw [hy]; exact ready.aarch64)
      py (encAt y hy) (by rw [hy]; exact matched) ram mem inv hy my) z ran
  have reg := st1bBi_finish_frame x _ u (by rw [hr]; exact ready.aarch64) ph (encAt u hr)
    (by rw [hr]; exact matched) ram mem inv hr hm z good
  obtain ⟨y,d,r,m,q,walk⟩ := st1bBi_finish_completed_walk x _ u byte ph baseOk z reg good
  rw [hr] at walk
  exact ⟨y,d,r.trans hr,m.trans hm,q,walk⟩

end IsaWitness.Chip.GB10
end
