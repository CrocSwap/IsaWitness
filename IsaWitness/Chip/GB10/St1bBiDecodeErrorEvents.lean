/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiFinishErrorMemory
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveMemoryErrorMem
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.St1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.St1bBi.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.St1bBiEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBi.Binding
public import IsaWitness.Chip.GB10.SveDecoderErrorEvents
public import IsaWitness.Chip.GB10.St1bBiFailureRows
public import IsaWitness.Chip.GB10.St1bBiErrorMemory
public import IsaWitness.Std.Forms.Sve.St1bBi.Access
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes RegistryV2.Sve SimdLength
open RegistryV2 Cycle Cycle.Proof Leak
set_option autoImplicit false
set_option maxRecDepth 18000

theorem gb10_st1bBi_error_events {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some st1bBiKey)
    (ready : Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    {ex : exception} (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z) :
    EventsPrefix s z ∧ (dataVATraceV3 (eventDelta s z)).length ≤ 16 ∧
    ∀ row ∈ dataVATraceV3 (eventDelta s z), ∃ va, row = (some va,1,true) := by
  have active := (sve_selected_word q st1bBi (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  have encAt (u : State) (hr : u.regs = Register.SEE.set st1bBi.seeIndex s.regs) :
      ThisInstrA64 u.regs := by
    rw [hr]
    exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  rcases sve_decoder_error_events st1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ y hy my py => st1bBi_finish_taken x _ y (by rw [hy]; exact ready.aarch64)
      py (encAt y hy) (by rw [hy]; exact matched) ram mem inv hy my) z ran with
    ⟨pre,_,empty⟩ | ⟨_,u,hr,hm,he,ph,err⟩
  · exact ⟨pre,by rw [empty]; decide,by rw [empty]; simp⟩
  obtain ⟨pre,bound,rows⟩ :=
    st1bBi_finish_error_rows x _ u (by rw [hr]; exact ready.aarch64) ph
      (by rw [hr]; exact matched) ram mem inv hr hm host wb z err
  have delta : eventDelta s z = eventDelta u z := by unfold eventDelta; rw [he]
  rw [delta]
  refine ⟨(EventsPrefix.of_eq he).trans pre,?_,rows⟩
  rw [gb10_sve_length matched] at bound
  have widths := width_valid x
  simp at widths
  unfold lanes at bound
  rcases widths with h | h | h | h <;> rw [h] at bound <;>
    exact Nat.le_trans (Nat.le_of_lt_succ bound) (by decide)

end IsaWitness.Chip.GB10
end
