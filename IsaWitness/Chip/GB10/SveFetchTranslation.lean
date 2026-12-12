/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveFetchControls
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.SveFetchRam
import all IsaWitness.Chip.GB10.SveFetchCheck
import all IsaWitness.Chip.GB10.SveFetchStart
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
namespace IsaWitness.Chip.GB10.SveFetchExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem premises (u : Bool) : Mem.Store.MemPremises (st u) :=
  Ld1bRegistry.mem_setup 1 0 (-1) (some 123) rfl

private theorem fetch_scope (u : Bool) : InScope (st u) 0#64 wAcc wCfg where
  cfg := cfg0 u
  el0 := rfl
  nonsecure := accNS
  kind := Or.inr (Or.inl rfl)
  plain := S3StoreOkSat.scope.plain
  s1on := enabled1 u
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := S3StoreOkSat.scope.aa64el0
  noA32 := S3StoreOkSat.scope.noA32
  curSS := security u
  noSPE := S3StoreOkSat.scope.noSPE
  debugQuiet := debug u
  descMem := by
    intro a ha i hi
    rw [memOf_st] at ha
    have h := List.all_eq_true.mp (check_ok u).2.2 a ha
    have h2 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
    exact ⟨by rw [get?_st]; exact h2.1.1, h2.1.2, h2.2⟩

private theorem fetch_ok (u : Bool) :
    ∃ ats ng gp, (translate wCfg (memOf (st u)) (accessOf wAcc true) 0#64).alts =
      [⟨.ok 0x20000 ats ng gp, none⟩] := by
  rw [memOf_st]
  obtain ⟨ats, ng, gp, h, _⟩ := DcMappedSat.mappedOk_spec (check_ok u).1
  exact ⟨ats, ng, gp, h⟩

private theorem fetch_outcome (u : Bool) :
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
    exact (backed _ (Or.inr (by omega))).1

private theorem hyp (u : Bool) : SveFetchHyp (st u) wCfg wAcc := by
  have inv := Ld1bRegistry.inv_setup (u := st u) 1 0 (-1) (some 123) rfl []
  refine ⟨ready_for_fetch u,access u,fetch_outcome u,?_,rfl,inv.1.1.1.1.btt,rfl,
    inv.1.1.2.1.1,inv.1.1.1.2,ram⟩
  rw [aligned,memOf_st]
  exact List.isEmpty_iff.mp (check_ok u).2.1

end IsaWitness.Chip.GB10.SveFetchExample
