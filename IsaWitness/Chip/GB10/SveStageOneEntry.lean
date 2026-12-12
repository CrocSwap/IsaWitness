/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveFetchExec
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEncoding
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
import all IsaWitness.Std.Arch.Memory.Internal.StorePair
import all IsaWitness.Chip.GB10.SveFetchRegisters
public import IsaWitness.Chip.GB10.SveFetchFrame
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 2200000
public section

theorem sve_stage_one_entry {s sF sX : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (hReach : ReachExec s sF sX drawn w)
    (hal : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w) :
    (∃ pa u, Translate.okResult (Translate.translate c (Translate.memOf s) fetchAccess s.regs._PC) =
      some (pa,u) ∧ sX.mem = Translate.applyUpdate c.ee s.mem u) ∧
    sX.regs.gpr = s.regs.gpr ∧ sX.regs._P = s.regs._P ∧ sX.regs._Z = s.regs._Z := by
  have hg := SveFetchExample.setup_field (fun r => r.gpr)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H hReach
  have hz := SveFetchExample.setup_field (fun r => r._Z)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H hReach
  have hp := SveFetchExample.predicate_frame H hReach
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨hU4, _, hPC4, _, hFI4, hMem4, hCfg4, hFW4, hScopeT, hSCR4, hIT4⟩ :=
    sve_s4_chain s c acc H H.hnoReset s4 drawn hRF
  obtain ⟨w', hEqW, hRegsF, hStepF, alt, haltMem, pa0, a, g, p, haltOk, _⟩ :=
    sve_fetchInstr_ok_facts s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have hwEq : w = w' := (Prod.mk.inj hEqW).2
  subst hwEq
  have hMemX_F : sX.mem = sF.mem := userMid_mem_eq sF .__A64 w hStepF hMid
  have hIn : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  refine ⟨?_, hg, hp, hz⟩
  have scope0 : FetchScope s :=
    ⟨⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.noStep⟩, H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  have scope4 := hScopeT scope0
  have hw4 : fetchWord? s4 s4.regs._PC = some w := by rw [hFW4, hPC4]; exact view
  obtain ⟨tF, c4, pa4, u4, hrun4, hcfg4', hok4', _, hmem4', _⟩ := s4_fetchInstr_mapped s4 scope4 _ hw4
  rw [hPC4] at hrun4
  have hEqF : tF = sF := (EStateM.Result.ok.inj (hrun4.symm.trans hFetch)).2
  subst hEqF
  have hc4 : c4 = c := by
    have h1 : Translate.cfgAt s4 s4.regs._PC = some c := by rw [hCfg4, hPC4]; exact hIn.cfg
    rw [h1] at hcfg4'; exact Option.some.inj hcfg4'.symm
  subst c4
  have hm4 : Translate.memOf s4 = Translate.memOf s := by unfold Translate.memOf; rw [hMem4]
  rw [hm4, hPC4] at hok4'
  rw [hMem4] at hmem4'
  exact ⟨pa4,u4,hok4',hMemX_F.trans hmem4'⟩

end
end IsaWitness.Chip.GB10
