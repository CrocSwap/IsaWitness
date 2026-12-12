/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMemoryProfile
public import IsaWitness.Chip.GB10.Ld1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
public import IsaWitness.Chip.GB10.Ld1bBiEntryRelease
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import IsaWitness.Std.Forms.Sve.Ld1bBi.Encode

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

theorem gb10_ld1bBi_handler_frame {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBiKey)
    (ready : Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    CycleSynchronousEntryConfig z.regs ∧ Cycle.KernelMaintainedCfg z.regs := by
  have hit := (sve_selected_word q ld1bBi (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word hit.2
  rw [← eq] at ran
  exact sve_memory_profile ld1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ => Ld1bRegistry.finish_taken x s latch matched ram mem inv) ex z ran kind

end IsaWitness.Chip.GB10
end
