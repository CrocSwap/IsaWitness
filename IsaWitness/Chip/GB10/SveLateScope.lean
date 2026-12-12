/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveLateImage
import all IsaWitness.Chip.GB10.SveLateControls
import IsaWitness.Chip.GB10.SveStageOneEntry
import IsaWitness.Chip.GB10.SveReachFetch
import IsaWitness.Chip.GB10.SveFetchSuccess
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.SveWordBytes
import all IsaWitness.Chip.GB10.SveWordTranslation
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
import all IsaWitness.Chip.GB10.DcMappedSat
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
import all IsaWitness.Chip.GB10.SveFetchTranslation
import all IsaWitness.Std.Release.Premises.AsyncRun
import all IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import IsaWitness.Std.Release.Premises.FetchAccMemory
import all IsaWitness.Chip.GB10.SveFetchStart
import all IsaWitness.Chip.Readiness
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SveLateExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
private theorem scope0 : InScope (st 0) 0#64 wAcc wCfg where
  cfg := cfg0 0
  el0 := rfl
  nonsecure := accNS
  kind := Or.inr (Or.inl rfl)
  plain := S3StoreOkSat.scope.plain
  s1on := enabled1
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := S3StoreOkSat.scope.aa64el0
  noA32 := S3StoreOkSat.scope.noA32
  curSS := security
  noSPE := S3StoreOkSat.scope.noSPE
  debugQuiet := debug
  descMem := (SveWordExample.fetch_scope 0).descMem
private theorem fetch_scope (w : BitVec 32) : InScope (st w) 0#64 wAcc wCfg := by
  have kept : Release.WalkBytesKept (st 0) (st w) 0#64 wAcc wCfg := by
    intro a ha i hi
    change a ∈ (translate wCfg (memOf (SveWordExample.st 0)) (accessOf wAcc true) 0#64).reads at ha
    rw [SveWordExample.memOf_st] at ha
    rw [show translate wCfg (fun a => (lookupList (SveWordExample.descs 0) a).getD 0) (accessOf wAcc true) 0#64 = _ from SveWordExample.restrict_read 0] at ha
    have h : a < 0x4000 := of_decide_eq_true (List.all_eq_true.mp SveWordExample.bounds a ha)
    change (SveWordExample.st w).mem.get? (a + i) = (SveWordExample.st 0).mem.get? (a + i)
    rw [SveWordExample.get?_st,SveWordExample.get?_st,SveWordExample.below w _ (by omega),
      SveWordExample.below 0 _ (by omega)]
  exact kept.scope scope0 rfl

private theorem access (w : BitVec 32) : ifetchAcc (st w) = some wAcc :=
  (Release.ifetchAcc_of_same_draw (t := st w) scope0 rfl rfl rfl).trans access0

private theorem fetch_ok (u : BitVec 32) :
    ∃ ats ng gp, (translate wCfg (memOf (st u)) (accessOf wAcc true) 0#64).alts =
      [⟨.ok 0x20000 ats ng gp, none⟩] := SveWordExample.fetch_ok u

private theorem fetch_outcome (u : BitVec 32) :
    FetchTranslationOutcome (st u) (st u).regs._PC wCfg wAcc := by
  refine .mapped (fetch_scope u) (premises u) ?_
  intro alt halt
  obtain ⟨ats, ng, gp, heq⟩ := fetch_ok u
  rw [aligned u, heq, List.mem_singleton] at halt
  subst alt
  refine ⟨0x20000, ats, ng, gp, rfl, ?_, by decide, ?_⟩
  · intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  · change ∀ i < 4, ((st u).mem.get? (0x20000 + i)).isSome
    intro i hi
    exact (SveWordExample.backed (u := u) _ (Or.inr (by omega))).1

private theorem hyp (u : BitVec 32) : SveFetchHyp (st u) wCfg wAcc := by
  have inv := Ld1bRegistry.inv_setup (u := st u) 0x25 4094 (-1) (some 0xab) rfl []
  refine ⟨ready u,access u,fetch_outcome u,?_,rfl,inv.1.1.1.1.btt,rfl,
    inv.1.1.2.1.1,inv.1.1.1.2,ram u⟩
  change (translate wCfg (memOf (SveWordExample.st u)) (accessOf wAcc true) 0#64).residuals = []
  rw [SveWordExample.memOf_st]
  exact List.isEmpty_iff.mp (SveWordExample.check_ok u).2.1

private theorem fetch_view (u : BitVec 32) :
    fetchWord? (st u) (st u).regs._PC = some (u) := by
  have result0 : okResult (translate wCfg (memOf (st u)) fetchAccess 0#64) = some (0x20000, none) := by
    obtain ⟨ats,ng,gp,heq⟩ := fetch_ok u
    obtain ⟨a', _, _, ha', _, hfa', _, _⟩ := ifetchAcc_run acc_eq
    rw [ha'] at hfa'
    rw [← hfa']
    unfold okResult
    rw [heq]
  have word := SveWordExample.instruction_bytes u
  rw [aligned]
  refine Eq.trans ?_ (congrArg some word)
  exact fetchWord_readWordLE (st u) 0#64 wCfg 0x20000 none (cfg0 u) (by decide) result0
    (by intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide)
    (by intro i hi; exact (SveWordExample.backed (u := u) (0x20000 + i) (Or.inr (by omega))).1)

private theorem receipt (u : BitVec 32) (quiet : CycleEventsSat.pendCheck (st u) = true) :
    ∃ sF sX drawn, ReachExec (st u) sF sX drawn (u) := by
  have H := hyp u
  obtain ⟨req,s0,s1,hd,hp⟩ := no_pending u quiet
  obtain ⟨s4,drawn,rf⟩ := sve_reach_fetch H hd hp
  obtain ⟨sF,sX,reach⟩ := sve_fetch_success H rf (by rw [aligned]; rfl) (fetch_view u)
  exact ⟨sF,sX,drawn,reach⟩

end IsaWitness.Chip.GB10.SveLateExample
