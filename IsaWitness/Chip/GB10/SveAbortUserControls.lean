/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAbortEndSyndrome
public import IsaWitness.Chip.GB10.SveFlagsFrame
import IsaWitness.Chip.GB10.SveReachedPc
import IsaWitness.Std.Release.Premises.EntryFlags
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Cycle.OutcomeDefs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000

/-- The exception return address and the flags saved by the actual abort
are the user PC and NZCV from before the instruction fetch. -/
public theorem sve_abort_user_controls {s sF sX z final : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc a : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {see : Int} {va : BitVec 64}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (trace : SveAbortTrace va a (Register.SEE.set see sX.regs) z)
    (ep : CycleEpilogueReady z) (branch : z.regs.__BranchTaken = true)
    (done : userEnd z = .ok () final) :
    let el := final.regs.PSTATE.EL
    let saved := final.regs.bank_BitVec_64 (spsrOf el)
    (el = EL1 ∨ el = EL2) ∧ final.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
    saved.extractLsb' 31 1 = s.regs.PSTATE.N ∧ saved.extractLsb' 30 1 = s.regs.PSTATE.Z ∧
    saved.extractLsb' 29 1 = s.regs.PSTATE.C ∧ saved.extractLsb' 28 1 = s.regs.PSTATE.V := by
  obtain ⟨levels,_,saved,before,rec,q,d,_,hr,_,reads,_,_,status⟩ :=
    sve_abort_end_syndrome trace ep branch done
  have a64 : before.regs.PSTATE.nRW = 0#1 := by
    rw [hr]
    exact (sve_reachExec_execInv H reach).2.2.1
  have flags := entrySpsrNzcv_proved before q.psr q rec d a64 reads.1 rfl
  rw [hr] at flags
  obtain ⟨n,zf,cflag,v⟩ := sve_fetch_flags H reach
  refine ⟨levels,saved.trans (sve_reached_pc H reach).1,?_⟩
  rw [status]
  exact ⟨flags.1.trans n,flags.2.1.trans zf,flags.2.2.1.trans cflag,flags.2.2.2.trans v⟩

end IsaWitness.Chip.GB10
