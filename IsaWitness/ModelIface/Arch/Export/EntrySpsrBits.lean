/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySpsrBits

/-!
# `Arch.Export.EntrySpsrBits`: the SPSR an exception entry saves carries DIT and SSBS

Thin interface for CertiFFI `ResumeUser` (F4; as `Arch.Export.EntrySpsrBtype`): the entry PSR has
`PSTATE.DIT` in bit 24 and `PSTATE.SSBS` in bit 12 (zero without FEAT_DIT / FEAT_SSBS), and the
saved SPSR keeps the PSR's bit `k` for `k ∉ {2, 3, 10, 11}`, so ERET restores DIT and SSBS.
-/

@[expose] public section
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
namespace IsaWitness.ModelIface.Arch.Export.EntrySpsrBits

/-- The PSR an AArch64 exception entry saves carries `PSTATE.DIT` in bit 24 when FEAT_DIT is
implemented, and zero there otherwise. -/
theorem psr_dit [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] (s : State)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (psr : BitVec 64) (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr) :
    psr.extractLsb' 24 1 =
      (if featureAt s.regs .FEAT_DIT then s.regs.PSTATE.DIT else 0#1) :=
  IsaWitness.ModelIface.Arch.EntrySpsrBits.psr_dit s hRW h64 psr hp

/-- The PSR an AArch64 exception entry saves carries `PSTATE.SSBS` in bit 12 when FEAT_SSBS is
implemented, and zero there otherwise. -/
theorem psr_ssbs [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] (s : State)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (psr : BitVec 64) (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr) :
    psr.extractLsb' 12 1 =
      (if featureAt s.regs .FEAT_SSBS then s.regs.PSTATE.SSBS else 0#1) :=
  IsaWitness.ModelIface.Arch.EntrySpsrBits.psr_ssbs s hRW h64 psr hp

/-- An entry's saved SPSR keeps the saved PSR's bit `k` for `k ∉ {2, 3, 10, 11}` (the `nvAdj`
and BTYPE updates); used at `k = 24` (DIT) and `k = 12` (SSBS). -/
theorem entrySpsr_bit (q : EntryQ) (rec : ExceptionRecord) (d : EntryDraws) (k : Nat)
    (hk : k < 64) (h3 : k < 2 ∨ 4 ≤ k) (h10 : k < 10 ∨ 12 ≤ k) :
    (entrySpsr q rec d).extractLsb' k 1 = q.psr.extractLsb' k 1 :=
  IsaWitness.ModelIface.Arch.EntrySpsrBits.entrySpsr_bit q rec d k hk h3 h10

end IsaWitness.ModelIface.Arch.Export.EntrySpsrBits
