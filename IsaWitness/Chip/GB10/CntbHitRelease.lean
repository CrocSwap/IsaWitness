/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbRelease
public import IsaWitness.Chip.GB10.CntbDecodeOutcome
import IsaWitness.Std.Forms.Sve.Cntb.Encode
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

theorem gb10_cntb_hit_release {real : Type} [SailReal real] (w : BitVec 32) (s : State)
    (hit : w &&& cntb.mask = cntb.value) (ready : RegistryV2.Ready cntb s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 w) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 w) s := by
  obtain ⟨x, rfl⟩ := encode_onto w hit
  exact ⟨gb10_cntb_outcome x s ready phase latch matched,
    gb10_cntb_terminal x s ready ((cycleExecReady_iff s).1 phase).1.off latch matched⟩

end IsaWitness.Chip.GB10
end
