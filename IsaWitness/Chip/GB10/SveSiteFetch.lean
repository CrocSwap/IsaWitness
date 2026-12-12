/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveSiteScope
import all IsaWitness.Chip.GB10.SveWordBytes
import all IsaWitness.Chip.GB10.SveSiteImage
import all IsaWitness.Chip.GB10.SveSitePremises
import all IsaWitness.Chip.GB10.SveSiteCheck
import all IsaWitness.Chip.GB10.SveSiteControls
import IsaWitness.Std.Release.Premises.FetchAccMemory
import all IsaWitness.Chip.GB10.SveFetchTranslation
import all IsaWitness.Std.Release.Premises.AsyncRun
import all IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.SveWordRam
import all IsaWitness.Chip.GB10.SveWordCheck
import all IsaWitness.Chip.GB10.SveWordStart
import all IsaWitness.Std.Arch.Fetch.FetchStmt
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Chip.GB10.DcMappedStart
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.Ld1bRegistryMemory
import all IsaWitness.Chip.GB10.CntbRegistryInv
import IsaWitness.Std.Cycle.Proof.S4Fetch
public import IsaWitness.Chip.GB10.Ld1bBrEntrySat
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryMemory
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SveSiteExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem fetch_ok (w : BitVec 32) :
    ∃ ats ng gp, (translate wCfg (memOf (image w)) (accessOf wAcc true) pc).alts =
      [⟨.ok 0x20000 ats ng gp, none⟩] := by
  rw [translation]
  have h := checked
  simp only [Bool.and_eq_true] at h
  obtain ⟨ats,ng,gp,eq,_⟩ := DcMappedSat.mappedOk_spec h.1.1
  exact ⟨ats,ng,gp,eq⟩

private theorem aligned (w : BitVec 32) : (image w).regs._PC = pc := rfl

private theorem fetch_outcome (w : BitVec 32) :
    FetchTranslationOutcome (image w) (image w).regs._PC wCfg wAcc := by
  refine .mapped (scope w) (premises w) ?_
  intro alt halt
  obtain ⟨ats,ng,gp,heq⟩ := fetch_ok w
  rw [aligned w, heq, List.mem_singleton] at halt
  subst alt
  refine ⟨0x20000, ats, ng, gp, rfl, ?_, by decide, ?_⟩
  · intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  · change ∀ i < 4, ((image w).mem.get? (0x20000 + i)).isSome
    intro i hi
    exact (SveWordExample.backed (u := w) _ (Or.inr (by omega))).1

private theorem hyp (w : BitVec 32) : SveFetchHyp (image w) wCfg wAcc := by
  have h := inv w
  refine ⟨ready w,access w,fetch_outcome w,?_,rfl,h.1.1.1.1.btt,rfl,
    h.1.1.2.1.1,h.1.1.1.2,ram w⟩
  rw [aligned,translation]
  have ok := checked
  simp only [Bool.and_eq_true] at ok
  exact List.isEmpty_iff.mp ok.1.2

private theorem fetch_view (u : BitVec 32) :
    fetchWord? (image u) (image u).regs._PC = some (u) := by
  have result0 : okResult (translate wCfg (memOf (image u)) fetchAccess pc) = some (0x20000, none) := by
    obtain ⟨ats,ng,gp,heq⟩ := fetch_ok u
    obtain ⟨a', _, _, ha', _, hfa', _, _⟩ := ifetchAcc_run acc_eq
    rw [ha'] at hfa'
    rw [← hfa']
    unfold okResult
    rw [heq]
  have word := SveWordExample.instruction_bytes u
  rw [aligned]
  refine Eq.trans ?_ (congrArg some word)
  exact fetchWord_readWordLE (image u) pc wCfg 0x20000 none (cfgPc u) (by decide) result0
    (by intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide)
    (by intro i hi; exact (SveWordExample.backed (u := u) (0x20000 + i) (Or.inr (by omega))).1)

/-- The PC is large enough to admit all fourteen positive offsets while
the fetch sees exactly the supplied word, using the configured TBI. -/
public theorem sve_site_image (w : BitVec 32) :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
      s.regs._PC = 0x0100000000000000#64 ∧ fetchWord? s s.regs._PC = some w := by
  exact ⟨image w,wCfg,wAcc,hyp w,(vheWitnessMatches (-1)).full,rfl,fetch_view w⟩

end IsaWitness.Chip.GB10.SveSiteExample
