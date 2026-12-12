/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrFinishPatternWalk
public import IsaWitness.Chip.GB10.St1bBrStageOnePc
public import IsaWitness.Chip.GB10.SveMemoryFinishOk
import all IsaWitness.Chip.GB10.Ld1bBiFinishFrame
public import IsaWitness.Chip.GB10.SveMemoryProfile
public import IsaWitness.Chip.GB10.St1bBrFinishTaken
import IsaWitness.Std.Forms.Sve.St1bBr.Binding
import IsaWitness.Std.Forms.Sve.St1bBr.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.St1bBrEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

public import IsaWitness.Chip.GB10.St1bWalkProfile
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveBaseProfile
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Chip.GB10.SveActiveBase
public import IsaWitness.Std.Forms.Sve.St1bBr.Body
import IsaWitness.Chip.GB10.St1bBrGate
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.ReadRun
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBr
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof

theorem gb10_st1bBr_pattern_walk {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some st1bBrKey)
    (ready : Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (z : State) (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    ∃ x : Fields, encode x = q.word ∧ (x.rm == 31#5) = false ∧ z.regs = Register.SEE.set st1bBr.seeIndex s.regs ∧
    let vl := (lengthAt s.regs).toNat
    let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
    let src := zValue (zt x) vl s.regs
    let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
    ∃ (y : State) (acc : AccessDescriptor), y.regs = Register.SEE.set st1bBr.seeIndex s.regs ∧ y.mem = s.mem ∧ SveByteWriteQ y 1 acc ∧
      Completed (fun i => Mem_set (addr i) 1 acc (lowByte src (width x) i))
        ((List.range' 0 (lanes x vl)).filter fun i => Mask.active m (width x) i) y z := by
  have active := (sve_selected_word q st1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,word⟩ := encode_onto q.word active.2
  rw [← word] at ran
  have encAt (u : State) (hr : u.regs = Register.SEE.set st1bBr.seeIndex s.regs) :
      ThisInstrA64 u.regs := by
    rw [hr]
    exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  obtain ⟨valid,u,hr,hm,ph,good⟩ := sve_memory_finish_ok st1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) ram mem inv
    (fun _ y hy my py => st1bBr_finish_taken x _ y (by rw [hy]; exact ready.aarch64)
      py (encAt y hy) (by rw [hy]; exact matched) ram mem inv hy my) z ran
  have reg := st1bBr_finish_frame x _ u (by rw [hr]; exact ready.aarch64) ph (encAt u hr)
    (by rw [hr]; exact matched) ram mem inv hr hm z good
  obtain ⟨y,d,r,m,q,walk⟩ := st1bBr_finish_pattern_walk x _ u ph (by rw [hr]; exact matched) z good
  rw [hr] at walk
  exact ⟨x,word,valid,reg.trans hr,y,d,r.trans hr,m.trans hm,q,walk⟩

end IsaWitness.Chip.GB10
end
