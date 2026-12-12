/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAbortTrace
public import IsaWitness.Chip.GB10.St1bBrFinishAbortMemory
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveDecoderErrorCut
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.St1bBrFinishTaken
import IsaWitness.Std.Forms.Sve.St1bBr.Binding
import IsaWitness.Std.Forms.Sve.St1bBr.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.St1bBrEntryRelease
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
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

theorem gb10_st1bBr_abort_memory {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some st1bBrKey)
    (ready : Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    {ex : exception} (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    : z.mem = s.mem ∨ ex = .Error_ExceptionTaken () ∧
      ∃ x : Fields, encode x = q.word ∧ (x.rm == 31#5) = false ∧
    let vl := (lengthAt s.regs).toNat
    let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
    let src := zValue (zt x) vl s.regs
    let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
    ∃ (y : State) (acc : AccessDescriptor), y.regs = Register.SEE.set st1bBr.seeIndex s.regs ∧ y.mem = s.mem ∧ SveByteWriteQ y 1 acc ∧
      Mask.anyActive m (width x) = true ∧
      ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State),
        ((List.range' 0 (lanes x vl)).filter fun i : Nat => Mask.active m (width x) i) = done ++ i :: rest ∧
        Completed (fun j : Nat => Mem_set (addr j) 1 acc (lowByte src (width x) j)) done y u ∧
        u.regs = y.regs ∧ ExecInvW [] y u ∧
        Mem_set (addr i) 1 acc (lowByte src (width x) i) u = .error (.User (.Error_ExceptionTaken ())) z ∧
        SveAbortTrace (addr i) acc y.regs z ∧ St1bFaultMemory (addr i) acc u z := by
  have active := (sve_selected_word q st1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  have encAt (u : State) (hr : u.regs = Register.SEE.set st1bBr.seeIndex s.regs) :
      ThisInstrA64 u.regs := by
    rw [hr]
    exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  rcases sve_decoder_error_cut st1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) ram mem inv
    (fun _ y hy my py => st1bBr_finish_taken x _ y (by rw [hy]; exact ready.aarch64)
      py (encAt y hy) (by rw [hy]; exact matched) ram mem inv hy my) z ran with
    same | ⟨valid,u,hr,hm,ph,bad⟩
  · exact .inl same
  have taken := st1bBr_finish_taken x _ u (by rw [hr]; exact ready.aarch64) ph (encAt u hr)
    (by rw [hr]; exact matched) ram mem inv hr hm ex z bad
  have kind : ex = .Error_ExceptionTaken () := by cases ex <;> first | contradiction | rfl
  subst ex
  rcases st1bBr_finish_abort_memory x _ u (by rw [hr]; exact ready.aarch64) ph (encAt u hr)
      (by rw [hr]; exact matched) ram mem inv hr hm z bad with same | trace
  · exact .inl (same.trans hm)
  · rw [hr,hm] at trace
    exact .inr ⟨rfl,x,eq,valid,trace⟩

end IsaWitness.Chip.GB10
end
