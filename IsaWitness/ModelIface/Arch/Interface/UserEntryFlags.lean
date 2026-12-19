/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Exception.Entry

@[expose] public noncomputable section

/-! # User Lane L1 Arch Interface: `entrySpsrNzcv` (saved NZCV flags in `entrySpsr`) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Arch.UserEntryFlags
set_option autoImplicit false

class Facts : Prop where
  entrySpsrNzcv : ∀ (s : State) (psr : BitVec 64) (q : EntryQ)
    (rec : ExceptionRecord) (d : EntryDraws),
    s.regs.PSTATE.nRW = 0#1 →
    Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr →
    q.psr = psr →
    (entrySpsr q rec d).extractLsb' 31 1 = s.regs.PSTATE.N ∧
    (entrySpsr q rec d).extractLsb' 30 1 = s.regs.PSTATE.Z ∧
    (entrySpsr q rec d).extractLsb' 29 1 = s.regs.PSTATE.C ∧
    (entrySpsr q rec d).extractLsb' 28 1 = s.regs.PSTATE.V

end IsaWitness.ModelIface.Arch.UserEntryFlags
