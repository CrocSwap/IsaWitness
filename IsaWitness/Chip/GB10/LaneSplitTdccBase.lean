/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
import all IsaWitness.Std.Arch.Translate.Internal.ArchFacts
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Model.UserView.LocAlg.Defs
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Chip.GB10.LaneSplitStart
import all IsaWitness.Chip.GB10.LaneSplitStart
public import IsaWitness.Chip.GB10.W11CfgScopeSatT
import all IsaWitness.Chip.GB10.W11CfgScopeSatT
import all IsaWitness.Chip.GB10.W11TdccMapped
import all IsaWitness.Chip.GB10.W11TdccRegs
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3W11CfgAtoms
public import IsaWitness.Chip.GB10.LaneSplitBody
import all IsaWitness.Chip.GB10.LaneSplitBody
import all IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.LaneSplitImage
import all IsaWitness.Chip.GB10.LaneSplitImage
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import IsaWitness.Std.Cycle.Proof.S4Fetch

public import IsaWitness.Chip.GB10.LaneSplitRam
import all IsaWitness.Chip.GB10.LaneSplitRam
import all IsaWitness.Chip.GB10.LaneSplitBaseRead
import all IsaWitness.Chip.GB10.LaneSplitScope
import all IsaWitness.Std.Arch.Memory.Internal.MemReadCross
public import IsaWitness.Chip.GB10.LaneSplitFetch
import all IsaWitness.Chip.GB10.LaneSplitFetch
import all IsaWitness.Std.Cycle.Proof.S7Complete
public import IsaWitness.Chip.GB10.LaneSplitClass
import all IsaWitness.Chip.Readiness
import all IsaWitness.Chip.Discharge
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1800000

private noncomputable def imageT : State :=
  { image with regs := { image.regs with
      bank_BitVec_64 := image.regs.bank_BitVec_64.set .MDSCR_EL1 0x1000#64 } }

private theorem cfgT : CfgScope imageT := by
  unfold CfgScope
  decide +kernel

private theorem controlT (va : BitVec 64) : cfgAt imageT va = cfgAt image va := by
  let l := Loc.bBitVec_64 .MDSCR_EL1
  let src : Regs := { image.regs with bank_BitVec_64 := fun _ => 0x1000#64 }
  have fr : Footprint.Frames [l] (l.copy src) := by
    intro r
    change l.copy r (l.copy src r) = r
    rw [LocAlg.copy_dst, LocAlg.copy_self]
  have no : ArchFacts.translationControlLocs.all (fun k => !(LocAlg.overlap k l)) = true := by
    unfold l
    decide +kernel
  apply ArchFacts.cfgAtControlLocal
  intro k hk
  have dis : ∀ j ∈ [l], LocAlg.overlap k j = false := by
    rintro j hj
    cases List.mem_singleton.mp hj
    simpa using List.all_eq_true.mp no k hk
  exact LocAlg.agreeAt_symm (LocAlg.frames_unchanged fr dis image.regs)

private theorem imageMPT : MemPremises imageT :=
  ⟨imageMP.lse2, imageMP.noMTE2, by decide +kernel⟩

private theorem ramT : Cycle.DataMemoryBacked imageT where
  cfg va := by rw [controlT]; exact imageRam.cfg va
  walkBacked va c h := imageRam.walkBacked va c ((controlT va).symm.trans h)
  pageBacked va c h := imageRam.pageBacked va c ((controlT va).symm.trans h)
  tablesProtected := by
    simp only [controlT]
    exact imageRam.tablesProtected
  littleEndian := by
    intro k
    exact of_decide_eq_true (List.all_eq_true.mp
      (by decide +kernel : accTypes.all (fun k => decide (runVal (BigEndian k) imageT = some false)) = true)
      k (mem_accTypes k))

private theorem scopeT : InScope imageT 0#64 wAcc wCfg where
  cfg := (controlT _).trans inScopeRW.cfg
  el0 := inScopeRW.el0
  nonsecure := inScopeRW.nonsecure
  kind := inScopeRW.kind
  plain := inScopeRW.plain
  s1on := inScopeRW.s1on
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := inScopeRW.aa64el0
  noA32 := inScopeRW.noA32
  curSS := inScopeRW.curSS
  noSPE := inScopeRW.noSPE
  debugQuiet := by decide +kernel
  descMem := inScopeRW.descMem

private theorem outcomeT : FetchTranslationOutcome imageT imageT.regs._PC wCfg wAcc := by
  refine .mapped scopeT imageMPT ?_
  intro alt halt
  obtain ⟨ats, ng, gp, heq⟩ := fetch_ok
  change alt ∈ (translate wCfg (memOf image) (accessOf wAcc true) 0#64).alts at halt
  rw [heq, List.mem_singleton] at halt
  subst alt
  refine ⟨0x20000, ats, ng, gp, rfl, ?_, by decide, ?_⟩
  · intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  · change ∀ i < 4, (image.mem.get? (0x20000 + i)).isSome
    intro i hi
    rw [imageGet]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide +kernel

end IsaWitness.Chip.GB10.LaneSplit
