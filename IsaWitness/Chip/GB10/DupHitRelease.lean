/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.DupRelease
public import IsaWitness.Chip.GB10.DupDecodeOutcome
import IsaWitness.Std.Forms.Sve.Dup.Encode
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Dup IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

theorem gb10_dup_hit_release {real : Type} [SailReal real] (w : BitVec 32) (s : State)
    (hit : w &&& dup.mask = dup.value) (ready : RegistryV2.Ready dup s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 w) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 w) s := by
  obtain ⟨x, rfl⟩ := encode_onto w hit
  exact ⟨gb10_dup_outcome x s ready phase latch matched,
    gb10_dup_release x s ready ((cycleExecReady_iff s).1 phase).1 latch matched⟩

end IsaWitness.Chip.GB10
end
