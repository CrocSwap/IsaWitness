/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureWriteBounds
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.SvcDecode

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureEntryCore` — prefix, bounds, changed, scalar (D1048) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

/-- Extract the faulting target prefix directly from `StructureEntry`. -/
theorem StructureEntry.prefix (h : StructureEntry real inv s t) :
    ∃ f x dr w, ReachExec s f x dr w ∧
      ∃ prior i rest, structureTargets w = prior ++ i :: rest ∧
        LaneAgree prior (projRegs s) (projRegs t) := by
  obtain ⟨_, _, f, x, dr, w, _, _, _, _, reach, _, _, _, _, _, same, pre, i, rest, eq, agree, _⟩ :=
    h
  exact ⟨f, x, dr, w, reach, pre, i, rest, eq, same.symm ▸ agree⟩

/-- Architectural target bound at a `StructureEntry` given the cycle's fetched word matches. -/
theorem StructureEntry.wordBound_of_reach (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w) :
    ∃ w, cycleA64Word s = some w ∧
      (∃ prior i rest, structureTargets w = prior ++ i :: rest ∧
        LaneAgree prior (projRegs s) (projRegs t)) ∧
      (let rt := targetReg (w.extractLsb' 0 5)
       if w.getLsbD 24 then
         LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2] (projRegs s) (projRegs t)
       else
         LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
           (projRegs s) (projRegs t)) := by
  obtain ⟨_, _, f, x, dr, w, _, _, _, _, reach, _, _, _, _, _, same, fault⟩ := h
  refine ⟨w, hword f x dr w reach, ?_, ?_⟩
  · obtain ⟨pre, i, rest, eq, agree, _⟩ := fault
    exact ⟨pre, i, rest, eq, same.symm ▸ agree⟩
  · rw [same]
    exact fault.wordBound

/-- A fault in a schedule of `n + 1` consecutive registers changes only the first `n`. -/
theorem StructureEntry.prefixTargets (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    {w : BitVec 32} (obs : cycleA64Word s = some w) {rt : Fin 32} {n : Nat}
    (sched : structureTargets w = laneTargets (n + 1) rt) :
    LaneAgree (laneTargets n rt) (projRegs s) (projRegs t) := by
  obtain ⟨word, actual, ⟨pre, i, rest, eq, agree⟩, _⟩ := h.wordBound_of_reach hword
  cases Option.some.inj (actual.symm.trans obs)
  rw [sched] at eq
  have len : pre.length ≤ n := by
    have := congrArg List.length eq
    simp only [laneTargets_length, List.length_append, List.length_cons] at this
    omega
  have hpre : pre = (laneTargets n rt).take pre.length := by
    rw [← laneTargets_take n pre.length rt len, eq]
    simp
  refine ⟨agree.1, fun j hj => agree.2 j fun hm => hj ?_⟩
  rw [hpre] at hm
  exact List.mem_of_mem_take hm

/-- A fault in a 2-register schedule changes at most the first target. -/
theorem StructureEntry.twoTargets (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    {w : BitVec 32} (obs : cycleA64Word s = some w) {rt : Fin 32}
    (sched : structureTargets w = laneTargets 2 rt) :
    LaneAgree [rt] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 1) sched

/-- A fault in a 1-register schedule leaves all user registers unchanged (`StructureEntryOne`). -/
theorem StructureEntry.singleTarget (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    {w : BitVec 32} (obs : cycleA64Word s = some w) {rt : Fin 32}
    (sched : structureTargets w = laneTargets 1 rt) :
    projRegs t = projRegs s :=
  (h.prefixTargets hword obs (n := 0) sched).nil_eq

/-- Any changed vector lane lies in a strict prefix of the schedule (`StructureEntryChanged`). -/
theorem StructureEntry.changed_in_prefix (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    {j : Fin 32} (hne : (projRegs t).vlow j ≠ (projRegs s).vlow j) :
    ∃ w, cycleA64Word s = some w ∧
      ∃ pre i rest, structureTargets w = pre ++ i :: rest ∧ j ∈ pre ∧
        2 ≤ (structureTargets w).length := by
  obtain ⟨w, obs, ⟨pre, i, rest, eq, agree⟩, _⟩ := h.wordBound_of_reach hword
  have hmem : j ∈ pre := agree.changed_mem hne
  have hpos : 1 ≤ pre.length := by
    cases pre with
    | nil => simp at hmem
    | cons _ _ => simp
  have hlen : 2 ≤ (structureTargets w).length := by
    rw [eq]
    simp only [List.length_append, List.length_cons]
    omega
  exact ⟨w, obs, pre, i, rest, eq, hmem, hlen⟩

/-- `StructureEntryScalar`, record form: every scalar user register is preserved. -/
theorem StructureEntry.scalar (h : StructureEntry real inv s t) :
    { projRegs s with vlow := (projRegs t).vlow } = projRegs t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, same, _, _, _, _, agree, _⟩ := h
  exact (same.symm ▸ agree).1

/-- `StructureEntryScalar`, field form. -/
theorem StructureEntry.scalarRegs (h : StructureEntry real inv s t) :
    (projRegs t).pc = (projRegs s).pc ∧ (projRegs t).sp = (projRegs s).sp ∧
      (projRegs t).gpr = (projRegs s).gpr ∧ (projRegs t).n = (projRegs s).n ∧
      (projRegs t).z = (projRegs s).z ∧ (projRegs t).c = (projRegs s).c ∧
      (projRegs t).v = (projRegs s).v ∧ (projRegs t).fpControl = (projRegs s).fpControl ∧
      (projRegs t).fpStatus = (projRegs s).fpStatus ∧ (projRegs t).tlsRW = (projRegs s).tlsRW ∧
      (projRegs t).tlsRO = (projRegs s).tlsRO := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, same, _, _, _, _, agree, _⟩ := h
  exact (same.symm ▸ agree).scalarRegs

end IsaWitness.Cycle.Proof.User.Lanes
