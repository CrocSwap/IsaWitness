/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloRelease
public import IsaWitness.Chip.GB10.WhileloDecodeOutcome
import IsaWitness.Std.Forms.Sve.Whilelo.Encode
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Whilelo IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

theorem gb10_whilelo_hit_release {real : Type} [SailReal real] (w : BitVec 32) (s : State)
    (hit : w &&& whilelo.mask = whilelo.value) (ready : RegistryV2.Ready whilelo s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 w) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 w) s := by
  obtain ⟨x, rfl⟩ := encode_onto w hit
  exact ⟨gb10_whilelo_outcome x s ready phase latch matched,
    gb10_whilelo_release x s ready ((cycleExecReady_iff s).1 phase).1 latch matched⟩

end IsaWitness.Chip.GB10
end
