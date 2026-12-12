/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.PtrueRelease
public import IsaWitness.Chip.GB10.PtrueDecodeOutcome
import IsaWitness.Std.Forms.Sve.Ptrue.Encode

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ptrue IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

theorem gb10_ptrue_hit_release {real : Type} [SailReal real] (word : BitVec 32) (s : State)
    (hit : word &&& ptrue.mask = ptrue.value)
    (ready : RegistryV2.Ready ptrue s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let action := __DecodeExecute (real := real) .__A64 word
    DecoderOutcome action s ∧ NoME action s ∧ KeepsBtt action s := by
  obtain ⟨x,rfl⟩ := encode_onto word hit
  have step := ((cycleExecReady_iff s).1 phase).1
  exact ⟨gb10_ptrue_outcome x s ready phase latch matched,
    gb10_ptrue_noME x s ready step.off latch matched,
    gb10_ptrue_btt x s ready step latch matched⟩

end IsaWitness.Chip.GB10
end
