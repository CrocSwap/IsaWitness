/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Chip.GB10.SveEntryGprFrame
public import IsaWitness.Chip.GB10.SveStageOnePreempt
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Arch.Exception.Internal.Entry
public import IsaWitness.Chip.GB10.SvePollReceipt
public import IsaWitness.Chip.GB10.SveObservedNone
import all IsaWitness.Std.UserView.Frame.Internal.BttCycle
import all IsaWitness.Std.UserView.CycleBttAssemblyDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception.SvcDecode IsaWitness.Chip
set_option autoImplicit false
open IsaWitness.Std.Cycle IsaWitness.Std.UserView.Btt IsaWitness.Std.Exception.Iesb

open IsaWitness.Std.Exception

theorem gb10_sve_interrupt_gpr {real : Type} [SailReal real]
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (absent : cycleA64Word s = none) :
    final.regs.gpr = s.regs.gpr := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,receipt,_⟩ :=
    gb10_sve_stage_one_preempt H matched aligned view ok absent
  exact sve_interrupt_gpr receipt
end IsaWitness.Chip.GB10
end
