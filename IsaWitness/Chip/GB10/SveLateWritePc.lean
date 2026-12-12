/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Chip.GB10.SveReachedPc
public import IsaWitness.Chip.GB10.SveAbortEndSyndrome
public import IsaWitness.Chip.GB10.SveVectorBranch
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.VheWitness

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

private theorem sve_late_write_pc {s sF sX z final : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc a : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (init : s.regs = Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs)
    (trace : SveAbortTrace 4096#64 a (Register.SEE.set see sX.regs) z)
    (ep : CycleEpilogueReady z) (branch : z.regs.__BranchTaken = true)
    (done : userEnd z = .ok () final) :
    final.regs._PC = 0x400#64 ∧ final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = 0#64 := by
  obtain ⟨levels,_,saved,before,rec,q,_,_,hr,_,reads,pc,_⟩ := sve_abort_end_syndrome trace ep branch done
  have pre := (sve_reached_pc H reach).1
  have impl := (sve_reachExec_execInv H reach).2.2.2
  have vb1 := SveFetchExample.setup_field _ (setupStable_b64 .VBAR_EL1 (by decide)
    (by decide) (by decide) (by decide) (by decide)) (fun _ => rfl) H reach
  have vb2 := SveFetchExample.setup_field _ (setupStable_b64 .VBAR_EL2 (by decide)
    (by decide) (by decide) (by decide) (by decide)) (fun _ => rfl) H reach
  rw [init] at vb1 vb2 pre impl
  refine ⟨pc.trans (sve_entry_vector_pc levels reads ?_ ?_ ?_ ?_ ?_ ?_ ?_),?_⟩
  · rw [hr]
    exact (sve_reachExec_execInv H reach).1.1.1.1.user.el0
  · rw [hr]; exact vb1
  · rw [hr]; exact vb2
  · rw [hr]
    exact (sve_reachExec_execInv H reach).1.1.1.1.user.noAArch32Above
  · rw [hr]
    exact (sve_reachExec_execInv H reach).1.1.1.1.user.aa64el0
  · rw [hr]
    change featureAt sX.regs .FEAT_AA32EL0 = false
    simp only [featureAt,impl]
    rfl
  · rw [hr]
    change haveEL sX.regs _ = true
    rcases levels with e | e <;> rw [e] <;> simp only [haveEL,featureAt,impl] <;> rfl
  · exact saved.trans pre

end IsaWitness.Chip.GB10
