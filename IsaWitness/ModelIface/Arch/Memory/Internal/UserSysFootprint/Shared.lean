/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.HintFootprint.Shared

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core IsaWitness.Std.Mem.CallFootprintCore
    IsaWitness.Std.Mem.CallFootprintFrames
open IsaWitness.Std.Mem.CallFootprintExtraFrames IsaWitness.Std.Mem.HintFootprint
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem.UserSysFootprint

theorem writeReg_bBitVec_128 (ws : List Loc) (k : Bank_BitVec_128) (v : BitVec 128) (hk :
    Loc.bBitVec_128 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_BitVec_128 k) v : SailM
        PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bBitVec_128 k) hk
  cases l with
  | bBitVec_128 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf, Regs.ref_BitVec_128,
        RegMap.set, hneq, hneq.symm,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bBitVec_56 (ws : List Loc) (k : Bank_BitVec_56) (v : BitVec 56) (hk :
    Loc.bBitVec_56 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_BitVec_56 k) v : SailM
        PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bBitVec_56 k) hk
  cases l with
  | bBitVec_56 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf, Regs.ref_BitVec_56,
        RegMap.set, hneq, hneq.symm,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bBitVec_16 (ws : List Loc) (k : Bank_BitVec_16) (v : BitVec 16) (hk :
    Loc.bBitVec_16 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_BitVec_16 k) v : SailM
        PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bBitVec_16 k) hk
  cases l with
  | bBitVec_16 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf, Regs.ref_BitVec_16,
        RegMap.set, hneq, hneq.symm,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bBitVec_4 (ws : List Loc) (k : Bank_BitVec_4) (v : BitVec 4) (hk : Loc.bBitVec_4 k
    ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_BitVec_4 k) v : SailM PUnit)
        := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bBitVec_4 k) hk
  cases l with
  | bBitVec_4 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf, Regs.ref_BitVec_4,
        RegMap.set, hneq, hneq.symm,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bVector_BitVec_64_16 (ws : List Loc) (k : Bank_Vector_BitVec_64_16) (v : Vector
    (BitVec 64) 16) (hk : Loc.bVector_BitVec_64_16 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_Vector_BitVec_64_16 k) v :
        SailM PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bVector_BitVec_64_16 k) hk
  cases l with
  | bVector_BitVec_64_16 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf,
        Regs.ref_Vector_BitVec_64_16, RegMap.set, hneq, hneq.symm,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bVector_BitVec_64_4 (ws : List Loc) (k : Bank_Vector_BitVec_64_4) (v : Vector
    (BitVec 64) 4) (hk : Loc.bVector_BitVec_64_4 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_Vector_BitVec_64_4 k) v :
        SailM PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bVector_BitVec_64_4 k) hk
  cases l with
  | bVector_BitVec_64_4 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf,
        Regs.ref_Vector_BitVec_64_4, RegMap.set, hneq, hneq.symm,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bVector_BitVec_64_7 (ws : List Loc) (k : Bank_Vector_BitVec_64_7) (v : Vector
    (BitVec 64) 7) (hk : Loc.bVector_BitVec_64_7 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_Vector_BitVec_64_7 k) v :
        SailM PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bVector_BitVec_64_7 k) hk
  cases l with
  | bVector_BitVec_64_7 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf,
        Regs.ref_Vector_BitVec_64_7, RegMap.set, hneq, hneq.symm,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bVector_BitVec_32_16 (ws : List Loc) (k : Bank_Vector_BitVec_32_16) (v : Vector
    (BitVec 32) 16) (hk : Loc.bVector_BitVec_32_16 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_Vector_BitVec_32_16 k) v :
        SailM PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bVector_BitVec_32_16 k) hk
  cases l with
  | bVector_BitVec_32_16 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf,
        Regs.ref_Vector_BitVec_32_16, RegMap.set, hneq, hneq.symm,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bVector_BitVec_32_4 (ws : List Loc) (k : Bank_Vector_BitVec_32_4) (v : Vector
    (BitVec 32) 4) (hk : Loc.bVector_BitVec_32_4 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_Vector_BitVec_32_4 k) v :
        SailM PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bVector_BitVec_32_4 k) hk
  cases l with
  | bVector_BitVec_32_4 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf,
        Regs.ref_Vector_BitVec_32_4, RegMap.set, hneq, hneq.symm,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bVector_BitVec_32_31 (ws : List Loc) (k : Bank_Vector_BitVec_32_31) (v : Vector
    (BitVec 32) 31) (hk : Loc.bVector_BitVec_32_31 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_Vector_BitVec_32_31 k) v :
        SailM PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bVector_BitVec_32_31 k) hk
  cases l with
  | bVector_BitVec_32_31 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf,
        Regs.ref_Vector_BitVec_32_31, RegMap.set, hneq, hneq.symm,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

local macro "def_field_leaf" thm:ident reg:ident fld:ident ty:term : command =>
  `(theorem $thm (ws : List Loc) (v : $ty) (hk : Loc.field .$fld ∈ ws) :
      ObservationFrame.Preserves (outside ws) (PreSail.writeReg $reg v : SailM PUnit) := by
    intro s; funext ⟨l, hl⟩
    have hne := hl (.field .$fld) hk
    cases l with
    | field f =>
      cases f <;> first | rfl | (simp [Loc.overlaps] at hne)
    | _ => rfl)

def_field_leaf writeReg_fZT0 Register._ZT0 «_ZT0» (BitVec 512)

omit hMF in
/-- `hintWrites` plus the EL0 system-operation writes (access-check traps, PAR / fault syndromes,
  SME state). -/
def userSysWrites : List Loc :=
  hintWrites ++ [.bBitVec_128 ._PAR_EL1,
    .bBitVec_64 .PAR_S,
    .bBitVec_64 .HDFGRTR_EL2,
    .bBitVec_64 .VTCR_EL2,
    .bVector_BitVec_64_16 .ICH_LR_EL2,
    .field .«_ZT0»,
    .bBitVec_64 .BRBINFINJ_EL1,
    .bBitVec_64 .PAR_NS,
    .bBitVec_64 .BRBSRCINJ_EL1,
    .bBitVec_64 .BRBTGTINJ_EL1]

omit hMF in
def userSysOutside : State → { l : Loc // ∀ w ∈ userSysWrites, w.overlaps l = false } → Regs :=
  outside userSysWrites

theorem userSys_sub_hint : ∀ w ∈ hintWrites, w ∈ userSysWrites := fun _ hw =>
    List.mem_append_left _ hw

theorem takeException_us (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    ObservationFrame.Preserves userSysOutside (AArch64_TakeException el rec ret off) :=
  outside_mono userSys_sub_hint (takeException_hint el rec ret off)

end IsaWitness.Std.Mem.UserSysFootprint
