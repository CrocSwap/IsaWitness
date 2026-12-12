/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

public theorem sve_decode_ok {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (phase : CycleExecReady s)
    (dec : (__DecodeA64 (real := real) s.regs._PC.toNat w : SailM Unit) s = .ok () t) :
    (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () t := by
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat w : SailM Unit) s) := by
    rw [dec]
    trivial
  exact (decodeExecute_eq_of_noSee w s ((cycleExecReady_iff s).1 phase).1.off clean).trans dec

end IsaWitness.Chip.GB10
