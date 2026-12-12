/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem bound {w : BitVec 32} {a : Nat}
    (ha : a ∈ (translate wCfg (memOf (image w)) (accessOf wAcc true) pc).reads) :
    a < 0x3ff9 := by
  rw [translation] at ha
  have bounds := checked
  simp only [Bool.and_eq_true] at bounds
  exact of_decide_eq_true (List.all_eq_true.mp bounds.2 a ha)

private theorem scope0 : InScope (image 0) pc wAcc wCfg where
  cfg := cfgPc 0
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
  descMem := by
    intro a ha i hi
    have h := bound ha
    have backed := SveWordExample.backed (u := 0) (a + i) (Or.inl (by omega))
    have small : (a + i) >>> 16 = 0 := by rw [shr16]; omega
    exact ⟨backed.1,by rw [small]; decide,by rw [small]; decide⟩

private theorem scope (w : BitVec 32) : InScope (image w) pc wAcc wCfg := by
  have kept : Release.WalkBytesKept (image 0) (image w) pc wAcc wCfg := by
    intro a ha i hi
    have h := bound ha
    change (SveWordExample.st w).mem.get? (a + i) = (SveWordExample.st 0).mem.get? (a + i)
    rw [SveWordExample.get?_st,SveWordExample.get?_st,SveWordExample.below w _ (by omega),
      SveWordExample.below 0 _ (by omega)]
  exact kept.scope scope0 rfl

private theorem access (w : BitVec 32) : ifetchAcc (image w) = some wAcc :=
  (Release.ifetchAcc_of_same_draw (t := image w) scope0 rfl rfl rfl).trans access0

end IsaWitness.Chip.GB10.SveSiteExample
