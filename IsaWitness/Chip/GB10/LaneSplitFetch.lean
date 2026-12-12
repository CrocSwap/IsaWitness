/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1800000

private def imageReadsOk (rs : List Nat) : Bool :=
  rs.all fun a => (List.range 8).all fun i =>
    (lookupList imageWords (a + i)).isSome && (a + i) >>> 16 != GIC_BASE.toNat &&
      (a + i) >>> 16 != UART_BASE.toNat
private theorem imagePc : image.regs._PC = 0#64 := rfl
private theorem imageMP : MemPremises image := memPremises_regs memBefore firstScope.execEL0 rfl
private def mappedOk : List Translate.Alt → Bool
  | [⟨.ok pa ats _ _, none⟩] => pa == 0x20000 && !ats.device
  | _ => false

private theorem mappedOk_spec {xs : List Translate.Alt} (h : mappedOk xs = true) :
    ∃ ats ng gp, xs = [⟨.ok 0x20000 ats ng gp, none⟩] ∧ ats.device = false := by
  unfold mappedOk at h
  split at h
  · rename_i pa ats ng gp
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    exact ⟨ats, ng, gp, by rw [h.1], h.2⟩
  · contradiction

private noncomputable abbrev imagePhys : PhysMem := fun a => (lookupList imageWords a).getD 0
private noncomputable abbrev fetchR := translate wCfg imagePhys (accessOf wAcc true) 0#64

set_option maxHeartbeats 4000000 in
private theorem fixture :
    mappedOk fetchR.alts = true ∧ fetchR.residuals.isEmpty = true ∧
    imageReadsOk fetchR.reads = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inScopeRW : InScope image 0#64 wAcc wCfg where
  cfg := (Translate.Proof.cfgAt_regs_only beforeX image _ rfl).trans ((beforeW.2.2.2.2.1 _).trans cfg_eq)
  el0 := rfl
  nonsecure := accNS
  kind := Or.inr (Or.inl rfl)
  plain := S3StoreOkSat.scope.plain
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := S3StoreOkSat.scope.aa64el0
  noA32 := S3StoreOkSat.scope.noA32
  curSS := curSS
  noSPE := S3StoreOkSat.scope.noSPE
  debugQuiet := S3StoreOkSat.scope.debugQuiet
  descMem := by
    intro a ha i hi
    rw [imageMem] at ha
    have h := List.all_eq_true.mp fixture.2.2 a ha
    have h2 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
    exact ⟨by rw [imageGet]; exact h2.1.1, h2.1.2, h2.2⟩

private theorem fetch_ok :
    ∃ ats ng gp, (translate wCfg (memOf image) (accessOf wAcc true) 0#64).alts =
      [⟨.ok 0x20000 ats ng gp, none⟩] := by
  rw [imageMem]
  obtain ⟨ats, ng, gp, h, _⟩ := mappedOk_spec fixture.1
  exact ⟨ats, ng, gp, h⟩

private theorem fetch_word {alt : Translate.Alt}
    (halt : alt ∈ (translate wCfg (memOf image) (accessOf wAcc true) image.regs._PC).alts)
    {pa a g p} (hok : alt.outcome = .ok pa a g p) :
    Cycle.readWordLE (applyUpdate wCfg.ee image.mem alt.update) pa = word := by
  obtain ⟨ats, ng, gp, heq⟩ := fetch_ok
  rw [imagePc, heq, List.mem_singleton] at halt
  subst alt
  cases hok
  exact atZero

private theorem fetch_outcome :
    FetchTranslationOutcome image image.regs._PC wCfg wAcc := by
  refine .mapped inScopeRW imageMP ?_
  intro alt halt
  obtain ⟨ats, ng, gp, heq⟩ := fetch_ok
  rw [imagePc, heq, List.mem_singleton] at halt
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


public theorem fetchSat : ∃ s : State, ∃ c a, DataMemoryBacked s ∧
    FetchTranslationOutcome s s.regs._PC c a ∧
    (∀ alt ∈ (translate c (memOf s) (accessOf a true) s.regs._PC).alts,
      ∀ pa ats ng gp, alt.outcome = .ok pa ats ng gp →
      Cycle.readWordLE (applyUpdate c.ee s.mem alt.update) pa = word) :=
  ⟨image, wCfg, wAcc, imageRam, fetch_outcome, fun _ h _ _ _ _ => fetch_word h⟩
end IsaWitness.Chip.GB10.LaneSplit

