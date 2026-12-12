/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrEventBound
public import IsaWitness.Chip.GB10.St1bBrFinishErrorEvents
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveAbortTrace
import IsaWitness.Chip.GB10.St1bBrFinishErrorMemory
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveDecoderErrorEvents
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

theorem gb10_st1bBr_error_events {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some st1bBrKey)
    (ready : Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : Leak.WBMap s)
    {ex : exception} (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    : Leak.EventsPrefix s z ∧
      (Leak.dataVATraceV3 (Leak.eventDelta s z)).length ≤
        Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8) ∧
      ∀ row ∈ Leak.dataVATraceV3 (Leak.eventDelta s z), ∃ va, row = (some va,1,true) := by
  have active := (sve_selected_word q st1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  have encAt (u : State) (hr : u.regs = Register.SEE.set st1bBr.seeIndex s.regs) :
      ThisInstrA64 u.regs := by
    rw [hr]
    exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  rcases sve_decoder_error_events st1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) ram mem inv
    (fun _ y hy my py => st1bBr_finish_taken x _ y (by rw [hy]; exact ready.aarch64)
      py (encAt y hy) (by rw [hy]; exact matched) ram mem inv hy my) z ran with
    ⟨pre,_,empty⟩ | ⟨_,u,hr,hm,he,ph,bad⟩
  · exact ⟨pre,by simp [empty],by simp [empty]⟩
  obtain ⟨pre,len,rows⟩ := st1bBr_finish_error_events x _ u (by rw [hr]; exact ready.aarch64) ph
    (by rw [hr]; exact matched) ram mem inv hr hm host wb z bad
  have delta : Leak.eventDelta u z = Leak.eventDelta s z := by unfold Leak.eventDelta; rw [he]
  rw [delta] at len rows
  refine ⟨(Leak.EventsPrefix.of_eq he).trans pre,Nat.le_trans len ?_,rows⟩
  have valid : ValidImplementedVectorLength (lengthAt s.regs) := roundedLength_valid _ _
  apply Nat.le_trans (st1bBr_lanes_bound x s.regs).1
  simp [ValidImplementedVectorLength] at valid
  rcases valid with h | h | h | h | h <;> rw [h] <;> decide

end IsaWitness.Chip.GB10
end
