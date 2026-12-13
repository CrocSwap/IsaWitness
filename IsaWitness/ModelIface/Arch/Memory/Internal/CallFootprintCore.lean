/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprintCore
import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# `CallFootprint` core projection and generic `writeReg` leaf facts

Defines `outside ws : State → { l : Loc // ∀ w ∈ ws, w.overlaps l = false } → Regs`, proves that
`ObservationFrame.Preserves (outside ws) c.run` yields `CallFrames k ws` (covering both `.ok` and
`.error`
via `resultState`), and provides the generic `PreSail.writeReg` leaf lemmas consumed by
`source_projection_frame` via `isawitness.sourceFrame.projectionFacts`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem.CallFootprintCore

/-- Whole-run preservation of `outside ws` implies `Agree [l]` for every `l` disjoint from `ws`. -/
theorem agree_of_outside {α : Type} {ws : List Loc} {m : SailM α}
    (h : ObservationFrame.Preserves (outside ws) m) (s : State) (l : Loc)
    (hl : ∀ w ∈ ws, w.overlaps l = false) :
    Agree [l] s.regs (resultState (m s)).regs := by
  intro l' hl'
  simp only [List.mem_singleton] at hl'
  subst l'
  have hcopy : l.copy (resultState (m s)).regs default = l.copy s.regs default := by
    have hEq := congrFun (h s) ⟨l, hl⟩
    cases hm : m s <;> simpa only [outside, ObservationFrame.stateOf, resultState, hm] using hEq
  calc
    l.copy s.regs (resultState (m s)).regs
        = l.copy (l.copy s.regs default) (resultState (m s)).regs :=
          (IsaWitness.Std.UserView.LocAlg.copy_src l s.regs default _).symm
    _   = l.copy (l.copy (resultState (m s)).regs default) (resultState (m s)).regs := by rw [hcopy]
    _   = l.copy (resultState (m s)).regs (resultState (m s)).regs :=
          IsaWitness.Std.UserView.LocAlg.copy_src l _ default _
    _   = (resultState (m s)).regs :=
          IsaWitness.Std.UserView.LocAlg.copy_self l _

theorem occLabel_outside (ws : List Loc) (site : Nat) :
    ObservationFrame.Preserves (outside ws) (PreSail.occLabel site : SailM ChoiceLabel) := by
  intro s; rfl

private theorem mem_of_all_contains {xs ws : List Loc} (h : xs.all (fun l => ws.contains l) = true)
    {x : Loc} (hx : x ∈ xs) : x ∈ ws := by
  have h1 := List.all_eq_true.mp h x hx
  exact List.contains_iff_mem.mp h1

private theorem pstate_mem_all (f : PField) : Loc.pstate f ∈ allPStateLocs := by
  cases f <;> decide

/-! ## Generic `PreSail.writeReg` leaf lemmas -/

theorem writeReg_gpr (ws : List Loc) (i : Nat) (hi : i < 31) (v : BitVec 64)
    (hk : Loc.gpr ⟨i, hi⟩ ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_gpr i hi) v : SailM PUnit)
        := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.gpr ⟨i, hi⟩) hk
  cases l with
  | gpr j =>
    have hneq : j.val ≠ i := by
      intro heq
      have : j = ⟨i, hi⟩ := Fin.ext heq
      subst this; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf, Regs.ref_gpr, hneq,
        hneq.symm, Vector.getElem_set_ne, modify, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_PSTATE (ws : List Loc) (v : ProcState) (h : allPStateIn ws = true) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg Register.PSTATE v : SailM PUnit) := by
  intro s; funext ⟨l, hl⟩
  cases l with
  | nzcv =>
    have hne := hl .nzcv (mem_of_all_contains h (by decide))
    simp [Loc.overlaps] at hne
  | pstate f =>
    have hne := hl (.pstate f) (mem_of_all_contains h (pstate_mem_all f))
    simp [Loc.overlaps] at hne
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_Z (ws : List Loc) (v : Vector (BitVec 2048) 32) (h : allZIn ws = true) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg Register._Z v : SailM PUnit) := by
  intro s; funext ⟨l, hl⟩
  cases l with
  | z i =>
    have hmem : Loc.z i ∈ allZLocs := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hne := hl (.z i) (mem_of_all_contains h hmem)
    simp [Loc.overlaps] at hne
  | vlow i =>
    have hmem : Loc.z i ∈ allZLocs := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hne := hl (.z i) (mem_of_all_contains h hmem)
    simp [Loc.overlaps] at hne
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_P (ws : List Loc) (v : Vector (BitVec 256) 16) (h : allPIn ws = true) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg Register._P v : SailM PUnit) := by
  intro s; funext ⟨l, hl⟩
  cases l with
  | p i =>
    have hmem : Loc.p i ∈ allPLocs := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hne := hl (.p i) (mem_of_all_contains h hmem)
    simp [Loc.overlaps] at hne
  | field f => cases f <;> rfl
  | _ => rfl

/-! ### Banked register leaf lemmas -/

theorem writeReg_bBitVec_2 (ws : List Loc) (k : Bank_BitVec_2) (v : BitVec 2) (hk : Loc.bBitVec_2 k
    ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_BitVec_2 k) v : SailM PUnit)
        := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bBitVec_2 k) hk
  cases l with
  | bBitVec_2 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf, Regs.ref_BitVec_2,
        RegMap.set, hneq, hneq.symm, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bBitVec_8 (ws : List Loc) (k : Bank_BitVec_8) (v : BitVec 8) (hk : Loc.bBitVec_8 k
    ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_BitVec_8 k) v : SailM PUnit)
        := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bBitVec_8 k) hk
  cases l with
  | bBitVec_8 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf, Regs.ref_BitVec_8,
        RegMap.set, hneq, hneq.symm, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bBitVec_32 (ws : List Loc) (k : Bank_BitVec_32) (v : BitVec 32) (hk :
    Loc.bBitVec_32 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_BitVec_32 k) v : SailM
        PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bBitVec_32 k) hk
  cases l with
  | bBitVec_32 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf, Regs.ref_BitVec_32,
        RegMap.set, hneq, hneq.symm, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bBitVec_64 (ws : List Loc) (k : Bank_BitVec_64) (v : BitVec 64) (hk :
    Loc.bBitVec_64 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_BitVec_64 k) v : SailM
        PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bBitVec_64 k) hk
  cases l with
  | bBitVec_64 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf, Regs.ref_BitVec_64,
        RegMap.set, hneq, hneq.symm, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bBool (ws : List Loc) (k : Bank_Bool) (v : Bool) (hk : Loc.bBool k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_Bool k) v : SailM PUnit) :=
        by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bBool k) hk
  cases l with
  | bBool k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf, Regs.ref_Bool, RegMap.set,
        hneq, hneq.symm, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bInt (ws : List Loc) (k : Bank_Int) (v : Int) (hk : Loc.bInt k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_Int k) v : SailM PUnit) :=
        by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bInt k) hk
  cases l with
  | bInt k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf, Regs.ref_Int, RegMap.set,
        hneq, hneq.symm, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bOption_InterruptID (ws : List Loc) (k : Bank_Option_InterruptID) (v : Option
    InterruptID)
    (hk : Loc.bOption_InterruptID k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_Option_InterruptID k) v :
        SailM PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bOption_InterruptID k) hk
  cases l with
  | bOption_InterruptID k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf,
        Regs.ref_Option_InterruptID, RegMap.set, hneq, hneq.symm, modify, modifyGet,
        MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bVector_BitVec_64_32 (ws : List Loc) (k : Bank_Vector_BitVec_64_32) (v : Vector
    (BitVec 64) 32)
    (hk : Loc.bVector_BitVec_64_32 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_Vector_BitVec_64_32 k) v :
        SailM PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bVector_BitVec_64_32 k) hk
  cases l with
  | bVector_BitVec_64_32 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf,
        Regs.ref_Vector_BitVec_64_32, RegMap.set, hneq, hneq.symm, modify, modifyGet,
        MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bVector_BitVec_64_64 (ws : List Loc) (k : Bank_Vector_BitVec_64_64) (v : Vector
    (BitVec 64) 64)
    (hk : Loc.bVector_BitVec_64_64 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_Vector_BitVec_64_64 k) v :
        SailM PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bVector_BitVec_64_64 k) hk
  cases l with
  | bVector_BitVec_64_64 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf,
        Regs.ref_Vector_BitVec_64_64, RegMap.set, hneq, hneq.symm, modify, modifyGet,
        MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

theorem writeReg_bVector_Bool_32 (ws : List Loc) (k : Bank_Vector_Bool_32) (v : Vector Bool 32)
    (hk : Loc.bVector_Bool_32 k ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_Vector_Bool_32 k) v : SailM
        PUnit) := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bVector_Bool_32 k) hk
  cases l with
  | bVector_Bool_32 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf, Regs.ref_Vector_Bool_32,
        RegMap.set, hneq, hneq.symm, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

/-! ### Direct struct field leaf lemmas (16 fields) -/

local macro "def_field_leaf" thm:ident reg:ident fld:ident ty:term : command =>
  `(theorem $thm (ws : List Loc) (v : $ty) (hk : Loc.field .$fld ∈ ws) :
      ObservationFrame.Preserves (outside ws) (PreSail.writeReg $reg v : SailM PUnit) := by
    intro s; funext ⟨l, hl⟩
    have hne := hl (.field .$fld) hk
    cases l with
    | field f =>
      cases f <;> first | rfl | (simp [Loc.overlaps] at hne)
    | _ => rfl)

def_field_leaf writeReg_BTypeNext Register.BTypeNext BTypeNext (BitVec 2)
def_field_leaf writeReg_Branchtypetaken Register.Branchtypetaken Branchtypetaken BranchType
def_field_leaf writeReg_FPCR Register.FPCR FPCR (BitVec 64)
def_field_leaf writeReg_FPSR Register.FPSR FPSR (BitVec 64)
def_field_leaf writeReg_PMUEventAccumulator Register.PMUEventAccumulator PMUEventAccumulator (Vector
    Int 31)
def_field_leaf writeReg_RC Register.RC RC (Vector (BitVec 64) 5)
def_field_leaf writeReg_SPESampleOpType Register.SPESampleOpType SPESampleOpType OpType
def_field_leaf writeReg_SP_EL0 Register.SP_EL0 SP_EL0 (BitVec 64)
def_field_leaf writeReg_SP_EL1 Register.SP_EL1 SP_EL1 (BitVec 64)
def_field_leaf writeReg_SP_EL2 Register.SP_EL2 SP_EL2 (BitVec 64)
def_field_leaf writeReg_SP_EL3 Register.SP_EL3 SP_EL3 (BitVec 64)
def_field_leaf writeReg_TSTATE Register.TSTATE TSTATE TMState
def_field_leaf writeReg_FFR Register._FFR «_FFR» (BitVec 256)
def_field_leaf writeReg_PC Register._PC «_PC» (BitVec 64)
def_field_leaf writeReg_ZA Register._ZA «_ZA» (Vector (BitVec 2048) 256)
def_field_leaf writeReg_BranchTaken Register.__BranchTaken «__BranchTaken» Bool


end IsaWitness.Std.Mem.CallFootprintCore
