/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
public import IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
variable {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}


theorem reachExec_mem_of_noUpdate (H : S3Hyp inv s c acc) (reach : ReachExec s sF sX drawn w)
    (hal : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    {pa : Nat} (noUpdate : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, none)) :
    sX.mem = s.mem := by
  obtain ⟨s4, hr, fetch, mid⟩ := reach
  obtain ⟨-, -, pc, -, -, mem, cfg, fw, scope, -, -⟩ :=
    s4_chain inv s c acc H.toS3HypBase H.hnoReset s4 drawn hr
  have sc : InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  have start : FetchScope s :=
    ⟨⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.noStep⟩,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, sc⟩⟩
  have hw : fetchWord? s4 s4.regs._PC = some w := by rw [fw, pc]; exact view
  obtain ⟨t, c', pa', u, hrun, hc, ok, -, hm, _⟩ := s4_fetchInstr_mapped s4 (scope start) _ hw
  rw [cfg, pc, sc.cfg] at hc
  cases hc
  have same : memOf s4 = memOf s := by unfold memOf; rw [mem]
  rw [same, pc, noUpdate] at ok
  cases ok
  rw [pc] at hrun
  have eq := (EStateM.Result.ok.inj (hrun.symm.trans fetch)).2
  subst t
  obtain ⟨_, _, _, step, _⟩ := fetchInstr_ok_facts inv s c acc H.toS3HypBase H.hnoReset
    H.noResidual H.hnoIllegal H.syncCfg H.nonSecure s4 drawn hr _ sF fetch
  rw [userMid_mem_eq sF .__A64 _ step mid, hm, mem]
  rfl

theorem fetchNoUpdateReads (H : S3Hyp inv s c acc) (reach : ReachExec s sF sX drawn w)
    (hal : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    {pa : Nat} (noUpdate : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, none))
    (i : Fin 8) :
    sX.mem.get? (0xff8 + i.val) = s.mem.get? (0xff8 + i.val) ∧
    sX.mem.get? (0x1000 + i.val) = s.mem.get? (0x1000 + i.val) := by
  rw [reachExec_mem_of_noUpdate H reach hal view noUpdate]
  exact ⟨rfl, rfl⟩

end
end IsaWitness.Std.Cycle.Proof
