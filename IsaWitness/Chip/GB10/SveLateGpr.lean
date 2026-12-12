/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAbortGpr
public import IsaWitness.Chip.GB10.SveAbortSaved
public import IsaWitness.Chip.GB10.SveEndRegs
public import IsaWitness.Chip.GB10.SveReachedPc
import all IsaWitness.Chip.GB10.SveFetchRegisters
public import IsaWitness.Chip.GB10.SveTakenBank
public import IsaWitness.Chip.GB10.SveTakenEnd
public import IsaWitness.Chip.GB10.SveAbortSyndrome
public import IsaWitness.Chip.GB10.SveEndMemory
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView
set_option autoImplicit false

open Cycle Cycle.Proof

theorem sve_late_gpr {va : BitVec 64} {a : AccessDescriptor} {r : Regs} {z : State}
    (trace : SveAbortTrace va a r z) :
    z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = r._PC ∧ z.regs.gpr = r.gpr :=
  ⟨(sve_abort_saved trace).1,sve_trap_gpr (.inr ⟨va,a,trace⟩)⟩

/-- For either late byte fault the saved PC and general registers at the
end of the cycle refer to the state before fetch. -/
theorem sve_late_end_gpr {s sF sX z final : State} {c : Translate.Cfg} {acc a : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (trace : SveAbortTrace 4096#64 a (Register.SEE.set see sX.regs) z)
    (ep : CycleEpilogueReady z) (branch : z.regs.__BranchTaken = true)
    (done : userEnd z = .ok () final) :
    final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
    final.regs.gpr = s.regs.gpr := by
  have initial := SveFetchExample.setup_field (fun r => r.gpr)
    ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩ (fun _ => rfl) H reach
  obtain ⟨saved,gpr⟩ := sve_late_gpr trace
  rw [sve_taken_bank ep branch done,(sve_taken_end ep branch done).2.1,(sve_end_regs ep done).1]
  exact ⟨saved.trans (sve_reached_pc H reach).1,gpr.trans initial⟩

end IsaWitness.Chip.GB10
end
