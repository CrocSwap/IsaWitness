/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.BtiEffects.Defs
import IsaWitness.ModelIface.Core.P.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.P.Model.BtiStep

public noncomputable section

-- CORE: the effects of a `BtiStep` specification follow from the effects of its execute program.
/-!
# Effects of `BtiStep` specifications (schema v2.3.1b)

A `BtiStep.spec` adds to the family's execute program the decode prefix (the `SEE` write and the
decode's unused
draws) and, with FEAT_BTI, the branch-target check. `BtiStep.effects` builds the `FormEffects` of
the specification
from the effects of the execute program alone: its writes plus `SEE`, its calls plus the
branch-target exception, its
choices, and its raise flag.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.BtiStep

variable {F : Type}

theorem gpr_mem_allGprs (i : Fin 31) : Loc.gpr i ∈ allGprs := by simp [allGprs]

theorem bumps_writes {ws : List Loc} (ks : List Nat) {p : Prog} (h : p.Writes ws) : (bumps ks
    p).Writes ws := by
  induction ks with
  | nil => exact h
  | cons k ks ih => exact .bump ih

theorem bumps_calls {cs : List CallKind} (ks : List Nat) {p : Prog} (h : p.Calls cs) : (bumps ks
    p).Calls cs := by
  induction ks with
  | nil => exact h
  | cons k ks ih => exact .bump ih

theorem bumps_choices {chs : List Nat} (ks : List Nat) {p : Prog} (h : p.ChoiceSites chs) :
    (bumps ks p).ChoiceSites chs := by
  induction ks with
  | nil => exact h
  | cons k ks ih => exact .bump ih

theorem bumps_noRaise (ks : List Nat) {p : Prog} (h : p.NoRaise) : (bumps ks p).NoRaise := by
  induction ks with
  | nil => exact h
  | cons k ks ih => exact .bump ih

theorem writes_mono {ws ws' : List Loc} (hw : ∀ l ∈ ws, l ∈ ws') {p : Prog} (h : p.Writes ws) :
    p.Writes ws' := by
  induction h with
  | done => exact .done
  | setRegs hfp _ ih => exact .setRegs (fun l hl => hw l (hfp l hl)) ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

theorem calls_mono {cs cs' : List CallKind} (hc : ∀ k ∈ cs, k ∈ cs') {p : Prog} (h : p.Calls cs) :
    p.Calls cs' := by
  induction h with
  | done => exact .done
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call hk _ ih => exact .call (fun s => hc _ (hk s)) ih
  | raise => exact .raise

theorem see_in (ws : List Loc) : ∀ l ∈ seeFootprint, l ∈ (Loc.bInt .SEE :: ws) := by
  intro l hl; simp [seeFootprint] at hl; simp [hl]

/-- The two cases of a `BtiStep` specification. -/
theorem mem_cases {E : ExecSpec F} {see : Int} {ks : List Nat} {c : Case F} (hc : c ∈ cases E see
    ks) :
    c = caseOff E see ks ∨ c = caseOn E see ks := by
  rcases List.mem_cons.1 hc with rfl | hc
  · exact .inl rfl
  rcases List.mem_cons.1 hc with rfl | hc
  · exact .inr rfl
  cases hc

/-- The effects of a `BtiStep` specification, from those of its execute program. -/
@[expose]
def effects {f : Form} (E : ExecSpec F) (ks : List Nat) (enc : F → BitVec 32) {em ei eo hidx hfl}
    (ws : List Loc) (hW : ∀ x, (E.prog x).Writes ws)
    (cs : List CallKind) (hC : ∀ x, (E.prog x).Calls cs)
    (chs : List Nat) (hCh : ∀ x, (E.prog x).ChoiceSites chs)
    (raises : Bool) (hR : raises = false → ∀ x, (E.prog x).NoRaise) :
    FormEffects (spec (f := f) E ks enc em ei eo hidx hfl) where
  writes := .bInt .SEE :: ws
  writes_ok := by
    intro c hc real _ x
    have hx := writes_mono (fun l hl => List.mem_cons_of_mem (Loc.bInt .SEE) hl) (hW x)
    rcases mem_cases hc with rfl | rfl
    · exact .setRegs (see_in ws) (bumps_writes ks hx)
    · exact .setRegs (see_in ws) (bumps_writes ks (.test (.call fun _ => hx) hx))
  calls := .branchTargetException :: cs
  calls_ok := by
    intro c hc real _ x
    have hx := calls_mono (fun k hk => List.mem_cons_of_mem CallKind.branchTargetException hk) (hC
        x)
    rcases mem_cases hc with rfl | rfl
    · exact .setRegs (bumps_calls ks hx)
    · exact .setRegs (bumps_calls ks (.test (.call (fun _ => List.mem_cons_self) fun _ => hx) hx))
  choices := chs
  choices_ok := by
    intro c hc real _ x
    rcases mem_cases hc with rfl | rfl
    · exact .setRegs (bumps_choices ks (hCh x))
    · exact .setRegs (bumps_choices ks (.test (.call fun _ => hCh x) (hCh x)))
  raises := raises
  raises_ok := by
    intro hr c hc real _ x
    rcases mem_cases hc with rfl | rfl
    · exact .setRegs (bumps_noRaise ks (hR hr x))
    · exact .setRegs (bumps_noRaise ks (.test (.call fun _ => hR hr x) (hR hr x)))
  raiseKinds_ok := by intros; exact Prog.raises_all _
  invisible_sub := by simp

end IsaWitness.Std.BtiStep
