/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiFinishAbortTrace
public import IsaWitness.Chip.GB10.SveMemoryFinishError
public import IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.Ld1bBiFinishLevel
public import IsaWitness.Chip.GB10.Ld1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
public import IsaWitness.Chip.GB10.Ld1bBiEntryRelease
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Forms.Sve

open IsaWitness.Std.SveAccess

/-- At a non-SP LD1B BI site a taken decoder exception is either already
present without the transfer or comes from a specific active byte read. -/
theorem gb10_ld1bBi_abort_trace {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBiKey)
    (ready : Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User (.Error_ExceptionTaken ())) z)
    (hBase : (q.word.extractLsb' 5 5).toNat ≠ 31) :
    let entry := {s with regs := Register.SEE.set ld1bBi.seeIndex s.regs}
    let bti := featureAt entry.regs .FEAT_BTI
    (withVL fun _ => gate bti (EodCases.eodW bti (checkSVE .done))).run entry =
      .error (.User (.Error_ExceptionTaken ())) z ∨
    ∃ (x : Fields) (u : State), encode x = q.word ∧ u.regs = entry.regs ∧ u.mem = s.mem ∧
      CycleExecReady u ∧
      (finish x (lengthAt s.regs).toNat).run u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Ld1bRegistry.AbortTrace x (lengthAt s.regs).toNat u z := by
  have hit := (sve_selected_word q ld1bBi (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word hit.2
  rw [← eq] at ran hBase
  rw [field_rn] at hBase
  rcases sve_memory_finish_error ld1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ => Ld1bRegistry.finish_taken x s latch matched ram mem inv) z ran with
    gateOnly | ⟨_,u,hr,hm,ph,bad⟩
  · exact .inl gateOnly
  · exact .inr ⟨x,u,eq,hr,hm,ph,bad,
      Ld1bRegistry.finish_abort_trace x s latch matched ram mem inv u hr hm ph z bad hBase⟩

end IsaWitness.Chip.GB10
end
