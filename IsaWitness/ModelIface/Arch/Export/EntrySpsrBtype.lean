/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySpsrBtype

/-!
# `Arch.Export.EntrySpsrBtype`: the SPSR an exception entry saves carries BTYPE

Thin interface for CertiFFI `ResumeUser` (boss thin-interface rework): the entry PSR has
`PSTATE.BTYPE` in bits 11:10 (zero without FEAT_BTI), the saved SPSR keeps them, and so from an
AArch64 state with `PSTATE.BTYPE = 0` the saved SPSR has BTYPE zero (ERET restores BTYPE = 0).
-/

@[expose] public section
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
namespace IsaWitness.ModelIface.Arch.Export.EntrySpsrBtype

/-- The PSR an AArch64 exception entry saves carries `PSTATE.BTYPE` in bits 11:10 when FEAT_BTI is
implemented, and zero there otherwise. -/
theorem psr_btype [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] (s : State)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (psr : BitVec 64) (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr) :
    psr.extractLsb' 10 2 =
      (if featureAt s.regs .FEAT_BTI then s.regs.PSTATE.BTYPE else 0#2) :=
  IsaWitness.ModelIface.Arch.EntrySpsrBtype.psr_btype s hRW h64 psr hp

/-- An entry's saved SPSR has BTYPE zero when the PSR it saved does. -/
theorem entrySpsr_btype (q : EntryQ) (rec : ExceptionRecord) (d : EntryDraws)
    (h : q.psr.extractLsb' 10 2 = 0#2) : (entrySpsr q rec d).extractLsb' 10 2 = 0#2 :=
  IsaWitness.ModelIface.Arch.EntrySpsrBtype.entrySpsr_btype q rec d h

/-- **Combined.** From an AArch64 state with `PSTATE.BTYPE = 0`, the SPSR an exception entry saves
from the PSR it read has BTYPE (bits 11:10) zero. -/
theorem entrySpsr_btype_zero [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] (s : State)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hbt : s.regs.PSTATE.BTYPE = 0#2) (q : EntryQ) (rec : ExceptionRecord) (d : EntryDraws)
    (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s q.psr) :
    (entrySpsr q rec d).extractLsb' 10 2 = 0#2 :=
  IsaWitness.ModelIface.Arch.EntrySpsrBtype.entrySpsr_btype_zero s hRW h64 hbt q rec d hp

end IsaWitness.ModelIface.Arch.Export.EntrySpsrBtype
