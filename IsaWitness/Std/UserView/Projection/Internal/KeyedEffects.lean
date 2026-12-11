/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.System.Keyed

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep IsaWitness.Std.LdstKit IsaWitness.Std.EodCases

namespace IsaWitness.Std.UserView
set_option autoImplicit false

/-- Exact SETREGS footprint of the row for this register operand. -/
def keyedWrites (row : SysRow) (target : BitVec 5) : List Loc :=
  if row.dir = .read then xFp target else row.writes

def keyedCalls : List CallKind := [.userSys, .systemAccessTrap, .branchTargetException]

/-- Effects common to the selector-indexed EL0 system access programs. -/
structure KeyedProgramEffects (writes : List Loc) (p : Prog) : Prop where
  writes_ok : p.Writes writes
  calls_ok : p.Calls keyedCalls
  choices_ok : p.ChoiceSites []
  raises_ok : p.NoRaise

-- CORE: assemble effects once for the two directions of the typed SysRow program.
private theorem row_effects (row : SysRow) (target : BitVec 5) :
    KeyedProgramEffects (keyedWrites row target) (row.prog target) := by
  unfold SysRow.prog
  cases direction : row.dir
  · have hw (v : BitVec 64) : (setX target v .done).Writes (keyedWrites row target) :=
      .setRegs (fun l hl => by simpa only [keyedWrites, direction, ↓reduceIte] using hl) .done
    exact ⟨.test (.skip (.peek hw)) (.call fun _ => .done),
      .test (.skip (.peek fun _ => .setRegs .done)) (.call (fun _ => by simp [Call.kind, keyedCalls]) fun _ => .done),
      .test (.skip (.peek fun _ => .setRegs .done)) (.call fun _ => .done),
      .test (.skip (.peek fun _ => .setRegs .done)) (.call fun _ => .done)⟩
  · exact ⟨.test (.skip (.peek fun _ => .setRegs
        (fun l hl => by simpa only [keyedWrites, direction, reduceCtorEq, ↓reduceIte] using hl) .done))
        (.call fun _ => .done),
      .test (.skip (.peek fun _ => .setRegs .done)) (.call (fun _ => by simp [Call.kind, keyedCalls]) fun _ => .done),
      .test (.skip (.peek fun _ => .setRegs .done)) (.call fun _ => .done),
      .test (.skip (.peek fun _ => .setRegs .done)) (.call fun _ => .done)⟩

private theorem entry_effects (e : SysTable.Entry) (target : BitVec 5) :
    KeyedProgramEffects (keyedWrites e.row target) (e.program target) := by
  let row := row_effects e.row target
  refine ⟨.peek ?_, .peek ?_, .peek ?_, .peek ?_⟩
  · intro trap
    cases trap
    · exact row.writes_ok
    · exact .skip (.call fun _ => .done)
  · intro trap
    cases trap
    · exact row.calls_ok
    · exact .skip (.call (fun _ => by simp [Call.kind, Exc.kind, keyedCalls]) fun _ => .done)
  · intro trap
    cases trap
    · exact row.choices_ok
    · exact .skip (.call fun _ => .done)
  · intro trap
    cases trap
    · exact row.raises_ok
    · exact .skip (.call fun _ => .done)

theorem keyed_decode_effects (see : Int) (bti : Bool) (entry : SysTable.Entry) (target : BitVec 5) :
    KeyedProgramEffects (seeFootprint ++ keyedWrites entry.row target)
      (decodePrefix see [] (eodW bti (entry.program target))) := by
  have body := entry_effects entry target
  have hw := BtiStep.writes_mono
    (ws' := seeFootprint ++ keyedWrites entry.row target)
    (fun _ h => List.mem_append_right _ h) body.writes_ok
  have hsee : ∀ l ∈ seeFootprint, l ∈ seeFootprint ++ keyedWrites entry.row target :=
    fun _ h => List.mem_append_left _ h
  cases bti
  · exact ⟨.setRegs hsee hw, .setRegs body.calls_ok, .setRegs body.choices_ok, .setRegs body.raises_ok⟩
  · exact ⟨.setRegs hsee (.test (.call fun _ => hw) hw),
      .setRegs (.test (.call (fun _ => by simp [Call.kind, Exc.kind, keyedCalls]) fun _ => body.calls_ok) body.calls_ok),
      .setRegs (.test (.call fun _ => body.choices_ok) body.choices_ok),
      .setRegs (.test (.call fun _ => body.raises_ok) body.raises_ok)⟩

end IsaWitness.Std.UserView

open IsaWitness.Std.UserView

namespace IsaWitness.Std.Forms.System.Mrs

/-- The effect interface for the same selector-indexed program used by `tableStep`. -/
theorem tableEffects (bti : Bool) (entry : SysTable.Entry) (x : Fields) :
    KeyedProgramEffects (seeFootprint ++ keyedWrites entry.row x.rt) (tableProgram bti entry x) :=
  keyed_decode_effects form.seeIndex bti entry x.rt


end IsaWitness.Std.Forms.System.Mrs

namespace IsaWitness.Std.Forms.System.Msr

/-- The effect interface for the same selector-indexed program used by `tableStep`. -/
theorem tableEffects (bti : Bool) (entry : SysTable.Entry) (x : Fields) :
    KeyedProgramEffects (seeFootprint ++ keyedWrites entry.row x.rt) (tableProgram bti entry x) :=
  keyed_decode_effects form.seeIndex bti entry x.rt


end IsaWitness.Std.Forms.System.Msr
